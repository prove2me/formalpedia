-- Prove2me | Theorems.hex_91.hex_ff.Thm_HiddenCodeSampling_theorem_4_3
-- name    : HiddenCodeSampling.theorem_4_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:17:49.398415+00:00
-- url     : https://prove2.me/theorems/91ffd02e-f633-5989-a962-9d6df5285f25
-- title:
--   Theorem 4.3 — coherent–Pauli mean gap $\mu_P(z)-\mu(z)\ge\epsilon^2/4$ (corrected: $z\ne E$)
-- statement:
--   Let $W\ge0$. There is $\epsilon_0>0$ such that for every $\epsilon\in(0,\epsilon_0]$, every $L\times L$ square torus with $L\ge3$, all controlled-phase angles $\theta_{pq}\in[\epsilon,2\epsilon]$ on the gate pairs and all single-qubit angles $|\alpha_p|\le2\epsilon$, and every check $z\in S_W=\{z\in\mathrm{Cyc}(G):0<|z|\le W\}$ other than the set of all $2L^2$ edges,
--
--   $$
--   \mu_P(z)-\mu(z)\ \ge\ \frac{\epsilon^2}{4}. \qquad (48)
--   $$
--
--   Here $\mu(z)$ is the expectation of $(-1)^{z\cdot x}$ for the honest coherent circuit and $\mu_P(z)$ the same expectation for the matched Pauli model. The theorem is the MeanTest gap that separates the honest distribution from the Pauli spoofer; Proposition 5.2 builds on it.
--
--   **Formalization Note** The constant $\epsilon_0$ depends on $W$ only, not on $L$ or the angles. The excluded check $E$ (all edges) lies in $S_W$ only when $W\ge2L^2$; in the paper's regime (fixed $W$, $n\to\infty$) it never does.
--
--   Differences from the source:
--   - correction: every $z\in S_W$ → every $z\in S_W$ with $|z|<2L^2$, i.e. $z\ne E$ (the all-edges check); reason: for $z=E$ no gate pair has exactly one qubit in $z$ and every vertex has degree $4$ in $z$, so the vertex of type (a)/(b) used in the proof does not exist; then $\mu-\mu_P$ is a sum over nonempty cuts with leading term $\sum_{\text{stars}}\prod\sin2\beta_p\ge0$, so $\mu_P(E)-\mu(E)<\epsilon^2/4$ for small $\epsilon$ (numerically: $L=3$, $\epsilon=0.02$ gives $-6.1\cdot10^{-4}$, evidence/torus_meangap.out); every other nonzero $z\in C_Z$ has a vertex of degree $2$
--   - reading: 'for a fixed W and a suitable ϵ > 0' → $\forall W\ \exists\epsilon_0>0\ \forall\epsilon\in(0,\epsilon_0]$, uniformly in $L$ and the angles; reason: the proof ends 'for appropriate ϵ' with an $O(\epsilon^4)$ remainder whose constant depends on $W$ only; Proposition 5.2 says 'sufficiently small fixed ϵ'
--   - reading: the square torus as a simple graph → $L\ge3$; reason: Section 2.2 considers simple graphs; the proof uses that every nonempty cut has at least four edges
--   - reading: controlled-phase gates on 'every nearest- and next-nearest-neighbor pair' → a gate on every unordered pair of distinct edges sharing a vertex or a face; reason: pp. 14, 20 ('every pair of edges incident to the same vertex') and 21 ('share a vertex or a face')
--   - encoding: $\mu(z)=\langle C_Z|U^\dagger X^zU|C_Z\rangle$ and $\mu_P(z)$ by (45) → expectations of $(-1)^{z\cdot x}$ under the coherent output law and under the raw Pauli law; reason: the same numbers: (21) and (45) are these expectations
-- source:
--   Deshpande, Fefferman, Ghosh, Gullans, Hangleiter, Efficiently verifiable quantum advantage using error correction, arXiv:2510.05262v2, Section 4.3.2, p. 20 (PDF 20), Theorem 4.3, Eq. (48); Eq. (39), (42)-(47), pp. 18-20; proof p. 21

import Mathlib
import Definitions.hex_3b.hex_6c.Def_HiddenCodeSampling_CoherentNoise

namespace HiddenCodeSampling

/-- **Theorem 4.3 (Coherent–Pauli mean gap)** (arXiv:2510.05262v2, p. 20; corrected: `z` is not the
all-edges check). For every fixed `W` there is `ϵ₀ > 0` such that for every `ϵ ∈ (0, ϵ₀]`, every
`L × L` square torus with `L ≥ 3`, all angles with `θ_pq ∈ [ϵ, 2ϵ]` on every gate pair and
`|α_p| ≤ 2ϵ` on every qubit, and every `z ∈ S_W` other than the set of all `2L²` edges,
`µ_P(z) − µ(z) ≥ ϵ²/4` (48). -/
theorem theorem_4_3 (W : ℕ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ L : ℕ, 3 ≤ L → ∀ (α : TEdge L → ℝ) (θ : Sym2 (TEdge L) → ℝ), AngleConditions ε α θ →
        ∀ z : TEdge L → ZMod 2, InSW W z → wt z < 2 * L ^ 2 →
          ε ^ 2 / 4 ≤ pauliMean α θ z - cohMean α θ z := by sorry

end HiddenCodeSampling
