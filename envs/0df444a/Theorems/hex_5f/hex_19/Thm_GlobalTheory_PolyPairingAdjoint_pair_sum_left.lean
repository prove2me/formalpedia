-- Prove2me | Theorems.hex_5f.hex_19.Thm_GlobalTheory_PolyPairingAdjoint_pair_sum_left
-- name    : GlobalTheory.PolyPairingAdjoint.pair_sum_left
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:53:57.351332+00:00
-- url     : https://prove2.me/theorems/5f19147c-7c57-4dcd-9881-d29fb8d1c910
-- title:
--   Poly Pairing Adjoint: pair sum left
-- statement:
--   The Poly Pairing Adjoint construction uses the pair sum left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ConstantCoeffSubst.lean#L91-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ConstantCoeffSubst.lean#L91-L96

import Mathlib
import Definitions.hex_6c.hex_d5.Def_ReciprocityTheory_DualLattices_DetPolyMulCayleyOmegaPow
import Definitions.hex_05.hex_da.Def_ReciprocityTheory_DualLattices_VEqZeroOfPowEqOne
import Definitions.hex_04.hex_19.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuation
import Definitions.hex_0a.hex_82.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ConstantCoeffSubst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh
noncomputable section
open GlobalTheory GlobalTheory.PolyPairingAdjoint
open MvPolynomial Finset
variable {R : Type*} [CommRing R] {κ : Type*}

theorem GlobalTheory.PolyPairingAdjoint.pair_sum_left {α : Type*} (s : Finset α) (f : α → MvPolynomial κ R)
    (Q : MvPolynomial κ R) : pair (∑ i ∈ s, f i) Q = ∑ i ∈ s, pair (f i) Q := by sorry
