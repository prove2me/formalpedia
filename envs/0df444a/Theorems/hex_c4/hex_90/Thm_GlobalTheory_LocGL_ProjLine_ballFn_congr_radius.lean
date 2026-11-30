-- Prove2me | Theorems.hex_c4.hex_90.Thm_GlobalTheory_LocGL_ProjLine_ballFn_congr_radius
-- name    : GlobalTheory.LocGL.ProjLine.ballFn_congr_radius
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:43:54.308845+00:00
-- url     : https://prove2.me/theorems/c490a3af-b42a-506a-880b-0f9adc00a94c
-- title:
--   Proj Line: ball Fn congr radius
-- statement:
--   The Proj Line construction uses the ball Fn congr radius property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BallFnMemAndOneMemOfSubMem.lean#L35-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BallFnMemAndOneMemOfSubMem.lean#L35-L39

import Mathlib
import Definitions.hex_0a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqSumBallFn
import Definitions.hex_ca.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BallFnMemAndOneMemOfSubMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel OnePoint GlobalTheory.LocGL.ProjLine
open GlobalTheory GlobalTheory.LocGL GlobalTheory.LocGL.ProjLine
variable {k : Type} [Field k] [ValuativeRel k]

theorem GlobalTheory.LocGL.ProjLine.ballFn_congr_radius (a : k) {r s : k} (h : valuation k r = valuation k s) : ballFn a r = ballFn a s := by sorry
