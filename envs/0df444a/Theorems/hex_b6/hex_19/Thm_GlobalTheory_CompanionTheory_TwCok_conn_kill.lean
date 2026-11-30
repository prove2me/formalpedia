-- Prove2me | Theorems.hex_b6.hex_19.Thm_GlobalTheory_CompanionTheory_TwCok_conn_kill
-- name    : GlobalTheory.CompanionTheory.TwCok.conn_kill
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:49:38.268176+00:00
-- url     : https://prove2.me/theorems/b61915a7-c53d-556e-94f0-3e9cad417d68
-- title:
--   Tw Cok: conn kill
-- statement:
--   The Tw Cok construction uses the conn kill property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BoundedCokernelLimitToLevel.lean#L42-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BoundedCokernelLimitToLevel.lean#L42-L46

import Mathlib
import Definitions.hex_14.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_TwistedRepresentations_Tens
import Definitions.hex_d3.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinianLimitLiftOfCompatibleStatement
import Definitions.hex_e4.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundedCokernelLimitToLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison CrystallineSemistableComparison.Tw
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TwCok
variable {W : Type} [CommRing W] {l : ℕ} {S S' : Sys.{1} W}

theorem GlobalTheory.CompanionTheory.TwCok.conn_kill (Q : LSeq l S S') (n : ℕ) (x : S.M n) : ((l : W) ^ n) • conn Q n x = 0 := by sorry
