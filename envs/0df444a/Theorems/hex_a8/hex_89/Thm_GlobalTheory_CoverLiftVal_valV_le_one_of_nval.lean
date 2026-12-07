-- Prove2me | Theorems.hex_a8.hex_89.Thm_GlobalTheory_CoverLiftVal_valV_le_one_of_nval
-- name    : GlobalTheory.CoverLiftVal.valV_le_one_of_nval
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:09:26.007665+00:00
-- url     : https://prove2.me/theorems/a88970c4-9d99-5443-99c7-78aedca976a0
-- title:
--   Cover Lift Val: val V le one of nval
-- statement:
--   The Cover Lift Val construction uses the val V le one of nval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BaseSectionsValuesIntegralAtCoverLift.lean#L17-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BaseSectionsValuesIntegralAtCoverLift.lean#L17-L29

import Mathlib
import Definitions.hex_b4.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoefMove
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_2b.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralFramedPointBaseChangeStable
import Definitions.hex_18.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspFormIntegralLatticeUnramifiedDescent
import Definitions.hex_84.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsFiniteExtensionIntegralFramedPointLiftCoveStatement
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_65.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseSectionsValuesIntegralAtCoverLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.NX Formalism.IndefR.FWT Formalism.IndefR.Lev GlobalTheory.CoverRead GlobalTheory.TowerCov GlobalTheory.Member
open scoped TensorProduct Matrix
open Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoverLiftVal

theorem GlobalTheory.CoverLiftVal.valV_le_one_of_nval {V K' : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field K']
    [Algebra V K'] [IsFractionRing V K'] {e : ℕ} (he : 0 < e) {x : K'} (h : 0 ≤ nval V e x) : valV V x ≤ 1 := by sorry
