-- Prove2me | Theorems.hex_9d.hex_75.Thm_GlobalTheory_GenericRatSec_powEq_of
-- name    : GlobalTheory.GenericRatSec.powEq_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:23:02.936333+00:00
-- url     : https://prove2.me/theorems/9d759a9a-385d-574c-9c39-ce80800fc016
-- title:
--   Generic Rat Sec: pow Eq of
-- statement:
--   The Generic Rat Sec construction uses the pow Eq of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRatSecUnitGenericFibre.lean#L216-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRatSecUnitGenericFibre.lean#L216-L247

import Mathlib
import Definitions.hex_9f.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SpecialFibreUnits
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_fd.hex_81.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_GlobalFunctionsDvrOpen
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
import Definitions.hex_38.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRatSecUnitGenericFibre
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_ea.hex_7e.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_res_res__b0a8af1c3378
import Theorems.hex_84.hex_51.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullU_res
import Theorems.hex_1a.hex_13.Thm_ReciprocityTheory_ChartRestriction_G_DVR_res_pullU_eq
import Theorems.hex_1e.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_pullU_res
import Theorems.hex_96.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_res_pullU_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.IndefiniteRowSideFullHecke.SpecialFibreUnits GlobalTheory.Cartier
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GenericRatSec
open ReciprocityTheory.ChartRestriction.G.DVR (res_res' pullU_res res_pullU_eq)
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {ϖ : O} {Z : Scheme.{0}} (f : Z ⟶ Spec (.of O)) (hϖ : Irreducible ϖ)
include hϖ

theorem GlobalTheory.GenericRatSec.powEq_of [IsIntegral Z] (D : LB Z) (sig : (D.pull (genericι f)).Gen) (M : ℕ) (n : ℤ)
    (gen : (lbPow D M).Gen)
    (H : ∀ (i : D.ι) (h : genericPoint Z ∈ D.U i),
      fnOf ((lbPow D M).U i) h (gen.s i).1 * fnOf ⊤ trivial (unifOn f ϖ) ^ n =
        (tau f hϖ D sig i : Z.functionField) ^ M) :
    PowEq f ϖ hϖ D sig M n gen := by sorry
