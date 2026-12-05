-- Prove2me | Theorems.hex_93.hex_00.Thm_GlobalTheory_CompanionTheory_Polarisation_degree_cnt
-- name    : GlobalTheory.CompanionTheory.Polarisation.degree_cnt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:14:25.511758+00:00
-- url     : https://prove2.me/theorems/9300a973-ddd2-5287-9744-a6ff37558b6f
-- title:
--   Polarisation: degree cnt
-- statement:
--   The Polarisation construction uses the degree cnt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsPermOfCntEq.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsPermOfCntEq.lean#L15-L17

import Mathlib
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_5a.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPermOfCntEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Polarisation

theorem GlobalTheory.CompanionTheory.Polarisation.degree_cnt {ι : Type} {m : ℕ} (f : Fin m → ι) : (cnt f).degree = m := by sorry
