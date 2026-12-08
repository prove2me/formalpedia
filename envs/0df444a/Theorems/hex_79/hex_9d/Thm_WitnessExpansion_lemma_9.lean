-- Prove2me | Theorems.hex_79.hex_9d.Thm_WitnessExpansion_lemma_9
-- name    : WitnessExpansion.lemma_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:54:38.086174+00:00
-- url     : https://prove2.me/theorems/799d5b54-73bb-5753-83f1-d2d23a1b857b
-- title:
--   Lemma 9 — sector data of $P_{4m}=P_4^{\otimes m}$
-- statement:
--   For $m\ge1$ and $P_{4m}=P_4^{\otimes m}$: $\sum_\ell B_\ell(P_{4m})z^\ell=P[z]^m$ and $\sum T_{\ell_1,\ell_2,\ell_3}(P_{4m})x^{\ell_1}y^{\ell_2}z^{\ell_3}=T[x,y,z]^m$ (F83).
--
--   Differences from the source:
--   - encoding: Majorana indices 1, …, 2n; n modes as n qubits → Fin (2n) (0-based) with the published FermiCap.Gaussian.majorana; basis Fin n → Fin 2; reason: index shift and relabelling
--   - encoding: generating functions Σ B_ℓ z^ℓ and Σ T_{ℓ1ℓ2ℓ3} x^{ℓ1}y^{ℓ2}z^{ℓ3} → genB n A : ℝ[X] (ℓ ≤ n) and genT n A : MvPolynomial (Fin 3) ℂ over ℓ1+ℓ2+ℓ3 ≤ n; reason: the polynomial identities are the coefficientwise statements; T is complex-valued by (F39)
--   - encoding: P_n, |η_r⟩⟨η_r|, P_4^{⊗m} (87)-(88), (F17)-(F18) → seedProj n; reason: seedProj (4+r) = |η_r⟩⟨η_r| and seedProj (4m) = P_4^{⊗m} by construction
-- source:
--   arXiv:2606.27105v1, Lemma 9, p. 62

import Mathlib
import Definitions.hex_1d.hex_33.Def_WitnessExpansion_Fermion

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section

namespace WitnessExpansion

open FermiCap.Gaussian


/-- **Lemma 9** (function for `P_{4m}`), arXiv:2606.27105v1, p. 62. For `m ≥ 1` and
`P_{4m} = P_4^{⊗m}` (the seed `P_n` at `n = 4m`),
`Σ_ℓ B_ℓ(P_{4m})z^ℓ = P[z]^m` and `Σ T_{ℓ₁,ℓ₂,ℓ₃}(P_{4m})x^{ℓ₁}y^{ℓ₂}z^{ℓ₃} = T[x,y,z]^m` (F83). -/
theorem lemma_9 (m : ℕ) (hm : 1 ≤ m) :
    genB (4 * m) (seedProj (4 * m)) = polyP ^ m ∧
    genT (4 * m) (seedProj (4 * m)) = polyT ^ m := by sorry

end WitnessExpansion
