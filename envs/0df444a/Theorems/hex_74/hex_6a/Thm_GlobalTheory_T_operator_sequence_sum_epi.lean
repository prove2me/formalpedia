-- Prove2me | Theorems.hex_74.hex_6a.Thm_GlobalTheory_T_operator_sequence_sum_epi
-- name    : GlobalTheory.T.operator_sequence_sum_epi
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T19:10:10.45448+00:00
-- url     : https://prove2.me/theorems/746a55a4-1015-5093-a478-f6fc6adb3523
-- title:
--   T: operator sequence sum epi
-- statement:
--   The T construction uses the operator sequence sum epi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OperatorSequenceSumEpiStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OperatorSequenceSumEpiStatement.lean#L7-L8

import Mathlib
import Definitions.hex_03.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OperatorSequenceSumEpi
import Mathlib
import Definitions.hex_4d.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KerSCShortExact
import Definitions.hex_62.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OperatorSequenceSumEpiStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.operator_sequence_sum_epi : ∀ {X : Scheme.{0}} {k : ℕ} {M : ℕ → X.Modules} {T : Fin k → ∀ e, M e ⟶ M (e + 1)} {d : ℕ}, OpSeq k M T d → ∀ e, Epi (KerSeq.sumMap T d e) := by sorry
