-- Prove2me | Theorems.hex_4d.hex_68.Thm_GlobalTheory_IsAmpleLB_exists_cover_of_dim_lt
-- name    : GlobalTheory.IsAmpleLB.exists_cover_of_dim_lt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:58:59.191955+00:00
-- url     : https://prove2.me/theorems/4d68032d-2ef2-59c4-ac23-396ff28e5c2d
-- title:
--   Is Ample LB: exists cover of dim lt
-- statement:
--   The Is Ample LB construction uses the exists cover of dim lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/IsFiniteLengthOfIsArtinianRingAnnihilator.lean#L127-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/IsFiniteLengthOfIsArtinianRingAnnihilator.lean#L127-L139

import Mathlib
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_dc.hex_26.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthRestrictScalarsEqSumInertiaDegOfSubset
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsSmulEqMapOfIsCompactOfIsQuasiSeparated
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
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
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.QCoh
universe u v
open GlobalTheory
variable {X : Scheme.{0}} {L : LB X}

theorem GlobalTheory.IsAmpleLB.exists_cover_of_dim_lt [NoetherianSpace X] (h : IsAmpleLB L) {Z : Set X}
    (hZ : IsClosed Z) {n : ℕ} (hn : topologicalKrullDim Z < n) :
    ∃ N, 1 ≤ N ∧ ∃ s : Fin n → (lbPow L N).Sec, (∀ i, IsAffineOpen (nonzeroLocus (s i))) ∧
      ∀ x ∈ Z, ∃ i, x ∈ nonzeroLocus (s i) := by sorry
