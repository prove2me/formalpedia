-- Prove2me | Theorems.hex_b6.hex_5b.Thm_GlobalTheory_CompanionTheory_Jp_Unif_jpUnif
-- name    : GlobalTheory.CompanionTheory.Jp.Unif.jpUnif
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:54:32.70029+00:00
-- url     : https://prove2.me/theorems/b65bc09d-1253-50ce-bfe4-2b01895010bf
-- title:
--   Unif: jp Unif
-- statement:
--   The Unif construction uses the jp Unif property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UniformBoundednessStatement.lean#L100-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UniformBoundednessStatement.lean#L100-L103

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_22.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformBoundednessStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.Unif

theorem GlobalTheory.CompanionTheory.Jp.Unif.jpUnif : JpUnif := by sorry
