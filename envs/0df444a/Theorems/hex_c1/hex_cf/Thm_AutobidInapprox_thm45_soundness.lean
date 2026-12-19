-- Prove2me | Theorems.hex_c1.hex_cf.Thm_AutobidInapprox_thm45_soundness
-- name    : AutobidInapprox.thm45_soundness
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:48:10.439557+00:00
-- url     : https://prove2.me/theorems/c1cf760b-2b5e-5b59-9323-91604edab522
-- title:
--   Theorem 4.5 soundness on the reduction instance: revenue $\le$ gadget term $+\,2d|\mathcal C|/\lambda+2|\mathcal C|/M+\mathrm{OPT}$
-- statement:
--   This is the soundness half of the proof of Theorem 4.5, stated for the actual reduction instance of Section 4.1.
--
--   Consider a label CSP with variables $z_1,\dots,z_d$ over a nonempty label set $\Sigma$ and a finite clause set $\mathcal C$, together with its reduction instance. The instance consists of $d$ label assignment gadgets scaled by $\eta$, plus one clause autobidder and one clause item per clause. The clause autobidder values its item at $1+\epsilon$, and the labels active in the clause value it at $1/M$. Assume
--
--   $$
--   \eta>0,\quad K>0,\quad \epsilon>0,\quad M\ge1,\quad \lambda>1,\quad \frac{\lambda M|\Sigma|}{K}<1,\quad \beta\le \eta M .
--   $$
--
--   The fifth condition makes the soundness threshold $\lambda M|\Sigma|/K+1$ of Lemma 4.3 smaller than $2$.
--
--   Then for every second-price sequence $(\boldsymbol m^{(t)},\boldsymbol x^{(t)})_{t=1}^T$ of the instance satisfying the $\beta$-approximate time-average RoS constraints (Definition 4.1), there is a labeling $z:[d]\to\Sigma$ such that
--
--   $$
--   \frac1T\sum_{t=1}^T\mathrm{Revenue}\bigl(\boldsymbol m^{(t)}\bigr)\;\le\;\eta\,d\,(|\Sigma|M+K)\;+\;d|\Sigma|\,\beta\;+\;\frac{2d|\mathcal C|}{\lambda}\;+\;\frac{2|\mathcal C|}{M}\;+\;\bigl|\{C\in\mathcal C: z\text{ satisfies }C\}\bigr|.
--   $$
--
--   In particular the average revenue is at most $\eta d(|\Sigma|M+K)+d|\Sigma|\beta+2d|\mathcal C|/\lambda+2|\mathcal C|/M+\mathrm{OPT}(\mathcal C)$. This is the bound obtained in the paper by combining (16) with Corollary 4.4 and the clause count in sound rounds. The term $d|\Sigma|\beta$ is the RoS slack available to the $d|\Sigma|$ label autobidders, which (16) leaves implicit. With the parameter choice of the paper ($\beta=\eta M$), it is at most $\delta|\mathcal C|$. Together with the completeness result, which gives a sequence with revenue at least $\mathrm{OPT}(\mathcal C)$, this yields the revenue gap that Theorem 4.5 transfers from Feige's MaxCover hardness.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, proof of Theorem 4.5 (pp. 32-33: bound (16), Corollary 4.4, sound-round clause count), Section 4.1 (pp. 19-20), Definition 4.1 (pp. 18-19)

import Mathlib
import Definitions.hex_6f.hex_f3.Def_AutobidInapprox_CspInstance
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Soundness of the Section 4 reduction** (arXiv:2602.09110v1, proof of Theorem 4.5, pp. 32-33:
bound (16) combined with Corollary 4.4 and "for each `t ∈ T_sound`, the number of hit clauses is at
most `OPT(C)`"). Let `η, K, ε > 0`, `M ≥ 1`, `λ > 1` with `λM|Σ|/K < 1` (so that the soundness
threshold `λM|Σ|/K + 1` of Lemma 4.3 is below `2`), and `β ≤ ηM`. Then every second-price sequence
of the reduction instance satisfying the `β`-approximate time-average RoS constraints has average
revenue at most
`η d(|Σ|M + K) + d|Σ|β + 2d|C|/λ + 2|C|/M + OPT(C)`,
where `OPT(C)` is witnessed by a labeling `z` (the number of clauses it satisfies). The term
`d|Σ|β` is the RoS slack of the `d|Σ|` label autobidders, which (16) leaves implicit. -/
theorem thm45_soundness (d : ℕ) (L ι : Type) [Fintype L] [Nonempty L] [Fintype ι]
    (cl : ι → Finset (Fin d × L)) (η M K ε β lam : ℝ) (hη : 0 < η) (hK : 0 < K) (hM : 1 ≤ M)
    (hε : 0 < ε) (hlam : 1 < lam) (hθ : lam * M * Fintype.card L / K < 1) (hβ : β ≤ η * M)
    (T : ℕ) (m : ℕ → (Fin d × L) ⊕ ι → ℝ)
    (x : ℕ → (Fin d × L) ⊕ ι → (Fin d × Option L) ⊕ ι → ℝ)
    (hseq : (cspInstance d L ι cl η M K ε).IsSecondPriceSeq T β m x) :
    ∃ z : Fin d → L, (cspInstance d L ι cl η M K ε).seqRevenue T m x ≤
      η * (d * (Fintype.card L * M + K)) + d * Fintype.card L * β +
        2 * d * Fintype.card ι / lam + 2 * Fintype.card ι / M +
        ((Finset.univ.filter (fun c => ∃ p ∈ cl c, z p.1 = p.2)).card : ℝ) := by
  sorry

end AutobidInapprox
