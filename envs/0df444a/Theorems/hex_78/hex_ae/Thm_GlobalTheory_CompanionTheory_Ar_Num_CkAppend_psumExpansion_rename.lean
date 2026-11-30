-- Prove2me | Theorems.hex_78.hex_ae.Thm_GlobalTheory_CompanionTheory_Ar_Num_CkAppend_psumExpansion_rename
-- name    : GlobalTheory.CompanionTheory.Ar.Num.CkAppend.psumExpansion_rename
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:45:10.904393+00:00
-- url     : https://prove2.me/theorems/78ae30a6-222f-548d-a581-73a618c147d5
-- title:
--   Ck Append: psum Expansion rename
-- statement:
--   The Ck Append construction uses the psum Expansion rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/LocalPairSplitSum.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/LocalPairSplitSum.lean#L25-L28

import Mathlib
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_27.hex_59.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LocalPairSplitSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.CkAppend

theorem GlobalTheory.CompanionTheory.Ar.Num.CkAppend.psumExpansion_rename (N k : ℕ) (i : Fin N) :
    psumExpansion N k i =
      rename (Sum.map (fun _ : Fin 1 => i) (fun _ : Fin 1 => i)) (psumExpansion 1 k 0) := by sorry
