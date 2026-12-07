-- Prove2me | Theorems.hex_6a.hex_17.Thm_GlobalTheory_ChiFibre_finite_int_congr
-- name    : GlobalTheory.ChiFibre.finite_int_congr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T18:46:52.930558+00:00
-- url     : https://prove2.me/theorems/6a17a32c-6072-55ce-8bf2-947c55bbd7f8
-- title:
--   Chi Fibre: finite int congr
-- statement:
--   The Chi Fibre construction uses the finite int congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EulerCharLineBundleFibreModpEqRatProjective.lean#L35-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EulerCharLineBundleFibreModpEqRatProjective.lean#L35-L38

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_14.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemChart
import Definitions.hex_68.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyHomologyEquiv
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallySubsingletonCohTwistZOfIsProjOver
import Definitions.hex_cf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsLocalizedModuleResBasicOpenOfQcqs
import Definitions.hex_aa.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankHomologyModPrimeUniversalCoefficientsStatement
import Definitions.hex_bf.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankZmodTensorHomologyZeroOfNoPTorsionStatement
import Definitions.hex_9a.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankRatHomologyStatement
import Definitions.hex_34.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechComplexLineBundleTermTorsionFreeCharZeroStatement
import Definitions.hex_96.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EulerCharLineBundleFibreModpEqRatProjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo
open GlobalTheory.LB (toMod)
open GlobalTheory.VB (degOfRank)
noncomputable section
open GlobalTheory GlobalTheory.ChiFibre
open GlobalTheory.AbLaw GlobalTheory.Adelic GlobalTheory.FieldChangeInter

theorem GlobalTheory.ChiFibre.finite_int_congr {M : Type*} [AddCommGroup M] {i₁ i₂ : Module ℤ M}
    (h : @Module.Finite ℤ M _ _ i₁) : @Module.Finite ℤ M _ _ i₂ := by sorry
