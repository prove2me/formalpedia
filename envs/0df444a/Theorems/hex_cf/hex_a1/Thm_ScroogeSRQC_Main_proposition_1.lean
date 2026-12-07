-- Prove2me | Theorems.hex_cf.hex_a1.Thm_ScroogeSRQC_Main_proposition_1
-- name    : ScroogeSRQC.Main.proposition_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:32:06.361352+00:00
-- url     : https://prove2.me/theorems/cfa11dff-7f12-5a90-a7fd-5e0d98d3f0b3
-- title:
--   Proposition 1 (corrected: asserted when the right side is at most $1/2$) — the proxy error $|\Xi^{(0)}_{2,1}[O]-1|\le|C|e^{-\Omega(l_C)}+\min(|\partial A|,|\partial C|)e^{-\Omega(\mathrm{dist}(A,C))}$
-- statement:
--   **Proposition 1.** There is a threshold $\xi^*$, independent of system size, such that for every depth parameter $\xi>\xi^*$ there are constants $K,c>0$ (depending only on $\xi$) with the following property. Consider the coarse-grained model with parameter $\xi$ on a vertex set $V\subseteq\mathbb Z^2$ and a partition $V=ABC$ satisfying conditions 1–5 (with parameters $r_{AC}$, $l_C$, reference vertex $v^\star$ and region $R_C$), and let $O=\sum_xc_x|x\rangle\langle x|^{\otimes2}$ with $c_x\ge0$, not all zero, be a diagonal two-copy observable on $A$. Put
--   $$\delta=|C|e^{-c\,l_C}+\min(|\partial A|,|\partial C|)\,e^{-c\,\mathrm{dist}(A,C)}.$$
--   If $\delta\le\tfrac12$, then
--   $$\big|\Xi^{(0)}_{2,1}[O]-1\big|\le K\delta .$$
--
--   $\Xi^{(0)}_{2,1}$ is the replica proxy (Eq. (B37) at $t=0,s=1,k=2$) for the relative error between the moments of the post-measurement ensemble and of the Scrooge ensemble; this is the rigorous part of the paper's evidence for the Scrooge Hypothesis.
--
--   **Formalization Note** $|C|$, $|\partial A|$, $|\partial C|$ count vertices; $\partial X$ is the set of vertices of $X$ with a $G$-neighbour outside $X$, and $\mathrm{dist}$ is the graph distance in $G$.
--
--   Differences from the source:
--   - correction: the bound (B45) for every partition satisfying conditions 1–5 → asserted when δ = |C|e^{−c l_C} + min(|∂A|,|∂C|)e^{−c dist(A,C)} ≤ 1/2; reason: the source's proof gives |Ξ − 1| = 1/r[I_A] − 1 ≤ P/(1 − P) with P = P[π is bad] (Eqs. (B68), (B78)) and P ≤ δ (Eq. (B63)); this is unbounded as P → 1 and no source argument covers δ ≥ 1/2, where Ξ ≥ 1 can grow like 2^{(number of components of A)} (each separable component flipped with probability about 1/2) and exceed any Kδ; excluded cases: partitions whose right side exceeds 1/2, where the printed e^{−Ω(·)} bound carries no content
--   - reading: e^{−Ω(l_C)}, e^{−Ω(dist(A,C))} with no prefactor, threshold ξ* → K e^{−c l_C}, K e^{−c dist(A,C)} with K, c > 0 depending only on ξ, and one absolute ξ*; reason: standard meaning of the Ω-notation; the proof's (B63) and (B61) constants depend only on ξ
--   - reading: contour removal (B55) 'by a representative spin configuration having γ as its only contour' in the definition of G_τ (B64) → removing a contour flips the spins of its interior: the vertices of C not connected, once its edges are removed, to C \ R_C or to a vertex of C with a neighbour outside C; reason: the k! representatives differ by a global flip, which would change the spin at v*; the cleaning-up intent (PDF pp. 25, 30: remove the small islands inside R_C) fixes the representative that agrees with the configuration away from the contour
--   - reading: 'connected set of edges', 'intersects the boundary of R_C or of A ∪ B' (condition 5), c-contour 'not connected to ∂C' (PDF p. 28) → dual-connected (face-connected) edge sets; containing an edge with exactly one endpoint in R_C or in A ∪ B; no edge dual-adjacent to an edge with exactly one endpoint in C; reason: contours are defined by face-connectivity of dual edges (PDF pp. 27–28); boundaries of vertex sets are read as edge boundaries
--   - encoding: any O = Σ_x c_x |x⟩⟨x|^{⊗2} with c_x ≥ 0 → c_x ≥ 0 not all zero; reason: for O = 0 both factors of Ξ containing O vanish and Ξ = 0/0 is undefined (the proof uses r[f_O] = 1, PDF p. 32)
--   - encoding: O ⊗ W_{∂B}(I) and ⟨M⟩ = tr(M ψ̃_{A∂B}^{⊗2}) on the qubits of A ∪ ∂B → operators on all qubits outside B, the identity on the qubits of C \ ∂B (which ψ̃ leaves in |0⟩); reason: the extra factors act as the identity; same values
-- source:
--   Y. Liu, M. McGinley, T. Schuster, D. Gosset, Conditional dependence and Scrooge ensembles in shallow random quantum circuits, arXiv:2608.12255v1, Appendix B 5, PDF p. 24, Proposition 1, Eq. (B45); definitions (B33), (B37), (B64) on PDF pp. 22–23, 30

import Mathlib
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Definitions.hex_17.hex_17.Def_ScroogeSRQC_Main_Basic
import Definitions.hex_84.hex_39.Def_ScroogeSRQC_Main_Coarse

noncomputable section

namespace ScroogeSRQC.Main

open Matrix MeasureTheory

/-- **Proposition 1** (arXiv:2608.12255v1, Appendix B 5, PDF p. 24, Eq. (B45); corrected: the
bound is asserted when its right side is at most `1/2`). There is a threshold `ξ*` such that for
every depth parameter `ξ > ξ*` there are constants `K, c > 0` with the following property. For
the coarse-grained model with parameter `ξ` on a vertex set `V ⊆ ℤ²` and a partition `ABC`
satisfying conditions 1–5 (with `r_AC`, `l_C`, `v*`, `R_C`), and every observable
`O = Σ_x c_x |x⟩⟨x|^{⊗2}` with `c_x ≥ 0` not all zero, writing
`δ = |C| e^{-c l_C} + min(|∂A|, |∂C|) e^{-c dist(A,C)}`, if `δ ≤ 1/2` then
`|Ξ^{(0)}_{2,1}[O] - 1| ≤ K δ`. -/
theorem proposition_1 : ∃ ξstar : ℕ, ∀ ξ : ℕ, ξstar < ξ → ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∀ (V A B C : Finset Z2) (vstar : Z2) (RC : Finset Z2) (rAC lC : ℕ),
      CoarseConditions V A B C vstar RC rAC lC →
      ∀ cx : (↥(qubitsIn V ξ A) → Bool) → ℝ, (∀ x, 0 ≤ cx x) → (∃ x, 0 < cx x) →
        let δ : ℝ := (C.card : ℝ) * Real.exp (-c * lC) +
          (min (cgBdry V A).card (cgBdry V C).card : ℕ) * Real.exp (-c * cgDist V A C)
        δ ≤ 1 / 2 → |proxyXi V ξ A B C RC vstar cx - 1| ≤ K * δ := by sorry

end ScroogeSRQC.Main
