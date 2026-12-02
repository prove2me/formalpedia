-- Prove2me | Theorems.hex_6d.hex_c8.Thm_P2M_GlobalTheory_CompanionTheory_CrisLog_dpw_mul__590c3e3b3bd6
-- name    : P2M_GlobalTheory_CompanionTheory_CrisLog_dpw_mul__590c3e3b3bd6
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T10:44:41.729912+00:00
-- url     : https://prove2.me/theorems/6dc806b7-0227-5cf1-b7dc-a93de7e72d60
-- title:
--   P2 M Global Theory Companion Theory Cris Log dpw mul  590c3e3b3bd6: P2 M Global Theory Companion Theory Cris Log dpw mul  590c3e3b3bd6
-- statement:
--   The P2 M Global Theory Companion Theory Cris Log dpw mul  590c3e3b3bd6 construction uses the P2 M Global Theory Companion Theory Cris Log dpw mul  590c3e3b3bd6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsLogUnique.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsLogUnique.lean#L14-L16

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_14.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLogUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CrisLog
variable {l : ℕ} [Fact l.Prime]

theorem P2M_GlobalTheory_CompanionTheory_CrisLog_dpw_mul__590c3e3b3bd6 {R : Type} [CommRing R] (k : ℕ) (c x : WittVector l R) :
    dpw k (c * x) = algebraMap _ (WL l R) c ^ k * dpw k x := by sorry

alias «GlobalTheory».«CompanionTheory».«CrisLog».«dpw_mul'» := P2M_GlobalTheory_CompanionTheory_CrisLog_dpw_mul__590c3e3b3bd6
