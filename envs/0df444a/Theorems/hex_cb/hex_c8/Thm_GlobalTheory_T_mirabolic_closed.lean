-- Prove2me | Theorems.hex_cb.hex_c8.Thm_GlobalTheory_T_mirabolic_closed
-- name    : GlobalTheory.T.mirabolic_closed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:17:01.80624+00:00
-- url     : https://prove2.me/theorems/cbc8e5c2-3393-5dd1-9821-5660ce0ba57b
-- title:
--   T: mirabolic closed
-- statement:
--   The T construction uses the mirabolic closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicClosedStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicClosedStatement.lean#L7-L8

import Mathlib
import Definitions.hex_36.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicClosed
import Definitions.hex_c7.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EGPgTrueEqLastIff
import Definitions.hex_49.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicClosedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZRes Topology
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mirabolic_closed : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ), IsClosed (Mir k n : Set (GL (Fin (n + 1)) k)) := by sorry
