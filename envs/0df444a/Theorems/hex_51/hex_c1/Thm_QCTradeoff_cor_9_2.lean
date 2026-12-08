-- Prove2me | Theorems.hex_51.hex_c1.Thm_QCTradeoff_cor_9_2
-- name    : QCTradeoff.cor_9_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:27:59.921561+00:00
-- url     : https://prove2.me/theorems/51c1c6db-e816-5b02-a8ea-5b92ff0e7826
-- title:
--   Corollary 9.2 — transitive symmetry: $Q^*(R,\mathcal P)=M(E,u,R)$ (corrected: $\mathcal P$ nonempty)
-- statement:
--   Let a finite group $G$ act transitively on the labels of a $G$-invariant set of pure states (Eq. (120)), and let $\mathcal P$ be a nonempty set of distributions on the labels, stable under the action (e.g. $\mathcal P=\mathcal P_E$). Then for every $R\ge0$,
--   $$Q^*(R,\mathcal P)=M(E,u,R),$$
--   where $u$ is the uniform distribution on the labels.
--
--   Differences from the source:
--   - correction: any AVS P stable under the action → hypothesis P nonempty; reason: for P = ∅ the AVS condition is vacuous, so Q*(R, ∅) = 0, while M(E, u, R) > 0 in general (e.g. R = 0: M(E, u, 0) = S(E_u) = 1 for E = {|0⟩, |1⟩} with the swap action); the proof needs an element of conv(P) to average over G
--   - generalization: "a projective unitary representation U_g" with (120) → unitaries U_g satisfying (120); reason: as in Theorem 9.1
--   - encoding: R a classical rate → hypothesis 0 ≤ R; reason: rates are nonnegative throughout the paper; for R < 0 the defining sets are empty
--   - encoding: finite group G → [Fintype G]; reason: as in Theorem 9.1
-- source:
--   P. Hayden, R. Jozsa, A. Winter, Trading quantum for classical resources in quantum data compression, arXiv:quant-ph/0204038v1, Corollary 9.2, p. 35

import Mathlib
import Definitions.hex_63.hex_c1.Def_QCTradeoff_AVS
import Definitions.hex_52.hex_35.Def_QCTradeoff_Symmetry

set_option autoImplicit false

open Matrix

namespace QCTradeoff

/-- **Corollary 9.2** (arXiv:quant-ph/0204038v1, p. 35; corrected: `P` nonempty). For an AVS `(E, P)`
with a transitive action of a finite group `G` on a `G`-invariant set of pure states, under which
the nonempty set `P` of distributions is stable (e.g. `P = P_E`), `Q*(R, P) = M(E, u, R)` with `u`
the uniform distribution, for every `R ≥ 0`. -/
theorem cor_9_2 {ι H : Type} [Fintype ι] [Fintype H] [DecidableEq H] (G : Type) [Group G]
    [Fintype G] [MulAction G ι] [MulAction.IsPretransitive G ι] (ψ : ι → H → ℂ)
    (hψ : ∀ i, IsUnitVec (ψ i)) (hG : IsGInvariantStates G ψ) (P : Set (ι → ℝ))
    (hP : P ⊆ stdSimplex ℝ ι) (hne : P.Nonempty) (hstab : ∀ p ∈ P, ∀ g : G, translate p g ∈ P)
    (R : ℝ) (hR : 0 ≤ R) :
    QstarAVS ψ P R = Mfun ⟨ψ, uniformDist ι⟩ R := by sorry

end QCTradeoff
