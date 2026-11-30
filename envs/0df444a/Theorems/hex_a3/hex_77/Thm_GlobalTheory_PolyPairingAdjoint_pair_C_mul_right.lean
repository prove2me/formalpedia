-- Prove2me | Theorems.hex_a3.hex_77.Thm_GlobalTheory_PolyPairingAdjoint_pair_C_mul_right
-- name    : GlobalTheory.PolyPairingAdjoint.pair_C_mul_right
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:53:40.780883+00:00
-- url     : https://prove2.me/theorems/a3772a2a-7f85-5b11-bd90-543ef4008523
-- title:
--   Poly Pairing Adjoint: pair C mul right
-- statement:
--   The Poly Pairing Adjoint construction uses the pair C mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ConstantCoeffSubst.lean#L76-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ConstantCoeffSubst.lean#L76-L81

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

theorem GlobalTheory.PolyPairingAdjoint.pair_C_mul_right (c : R) (P Q : MvPolynomial κ R) : pair P (C c * Q) = c * pair P Q := by sorry
