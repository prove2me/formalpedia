-- Prove2me | Theorems.hex_a1.hex_1a.Thm_GlobalTheory_IsAmpleLB_diffVanish_chiPic_of_suppDim_lt
-- name    : GlobalTheory.IsAmpleLB.diffVanish_chiPic_of_suppDim_lt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:07:12.812097+00:00
-- url     : https://prove2.me/theorems/a11a167c-8025-5c61-a6b7-753a61f3f048
-- title:
--   Is Ample LB: diff Vanish chi Pic of supp Dim lt
-- statement:
--   The Is Ample LB construction uses the diff Vanish chi Pic of supp Dim lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ExistsLinearMapMultilinearMapBaseChange.lean#L103-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ExistsLinearMapMultilinearMapBaseChange.lean#L103-L127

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
variable {X : Scheme.{0}} {k : Type v} [Field k] [Algebra k Γ(X, ⊤)] {F : X.Modules}

theorem GlobalTheory.IsAmpleLB.diffVanish_chiPic_of_suppDim_lt [IsLocallyNoetherian X] {A : LB X}
    (hA : IsAmpleLB A) [IsFiniteQC F] (h : FiniteCohTwists k F) {n : ℕ} (hn : suppDim F < n) :
    DiffVanish n (chiPic k F) := by sorry
