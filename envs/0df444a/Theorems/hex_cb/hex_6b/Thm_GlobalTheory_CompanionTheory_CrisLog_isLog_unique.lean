-- Prove2me | Theorems.hex_cb.hex_6b.Thm_GlobalTheory_CompanionTheory_CrisLog_isLog_unique
-- name    : GlobalTheory.CompanionTheory.CrisLog.isLog_unique
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:44:48.916508+00:00
-- url     : https://prove2.me/theorems/cb6b624d-62af-5a31-9078-549e6ca229d1
-- title:
--   Cris Log: is Log unique
-- statement:
--   The Cris Log construction uses the is Log unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsLogUnique.lean#L40-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsLogUnique.lean#L40-L45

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

theorem GlobalTheory.CompanionTheory.CrisLog.isLog_unique (A : PAlg l) (n : ℕ) (w : A.W) (y y' : A.Acr n) (h : IsLog A n w y)
    (h' : IsLog A n w y') : y = y' := by sorry
