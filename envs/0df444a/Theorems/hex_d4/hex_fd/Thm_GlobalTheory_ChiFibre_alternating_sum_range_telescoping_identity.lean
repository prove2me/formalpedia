-- Prove2me | Theorems.hex_d4.hex_fd.Thm_GlobalTheory_ChiFibre_alternating_sum_range_telescoping_identity
-- name    : GlobalTheory.ChiFibre.alternating_sum_range_telescoping_identity
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T18:47:12.299167+00:00
-- url     : https://prove2.me/theorems/d4fd481f-c77c-5efb-b5bb-bacbae11e5ce
-- title:
--   Chi Fibre: alternating sum range telescoping identity
-- statement:
--   The Chi Fibre construction uses the alternating sum range telescoping identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EulerCharLineBundleFibreModpEqRatProjective.lean#L22-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EulerCharLineBundleFibreModpEqRatProjective.lean#L22-L29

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

theorem GlobalTheory.ChiFibre.alternating_sum_range_telescoping_identity (a r : ℕ → ℤ) (m : ℕ) :
    ∑ n ∈ Finset.range m, (-1 : ℤ) ^ n * (a n + a (n + 1) - r (n + 1)) =
      ∑ n ∈ Finset.range m, (-1 : ℤ) ^ n * r n + (a 0 - r 0) + (-1) ^ m * (r m - a m) := by sorry
