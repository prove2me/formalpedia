-- Prove2me | Theorems.hex_b6.hex_15.Thm_GlobalTheory_DiffVanish_multiDiff_update_add_of_le_card
-- name    : GlobalTheory.DiffVanish.multiDiff_update_add_of_le_card
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:06:55.706779+00:00
-- url     : https://prove2.me/theorems/b615b386-f90c-5a32-a64a-59c376d1b728
-- title:
--   Diff Vanish: multi Diff update add of le card
-- statement:
--   The Diff Vanish construction uses the multi Diff update add of le card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ExistsLinearMapMultilinearMapBaseChange.lean#L80-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ExistsLinearMapMultilinearMapBaseChange.lean#L80-L86

import Mathlib
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_05.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsMvPolynomialOfIteratedBackwardDifferenceVa
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallySubsingletonCohTwistZOfIsProjOver
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh GlobalTheory.Twist GlobalTheory.CechPic
universe v
open GlobalTheory
variable {G M : Type*} [AddCommGroup G] [AddCommGroup M] {φ : G → M} {d : ℕ} {ι : Type*}
  [Fintype ι]

theorem GlobalTheory.DiffVanish.multiDiff_update_add_of_le_card [DecidableEq ι] (h : DiffVanish (d + 1) φ)
    (hd : d ≤ Fintype.card ι) (g : ι → G) (i : ι) (a b : G) :
    multiDiff (Function.update g i (a + b)) φ =
      multiDiff (Function.update g i a) φ + multiDiff (Function.update g i b) φ := by sorry
