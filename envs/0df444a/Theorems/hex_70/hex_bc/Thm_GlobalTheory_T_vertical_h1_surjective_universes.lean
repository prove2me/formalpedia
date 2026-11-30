-- Prove2me | Theorems.hex_70.hex_bc.Thm_GlobalTheory_T_vertical_h1_surjective_universes
-- name    : GlobalTheory.T.vertical_h1_surjective_universes
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:54:19.21625+00:00
-- url     : https://prove2.me/theorems/70bcff52-28df-4bba-907c-95fc55d38ec2
-- title:
--   T: vertical h1 surjective universes
-- statement:
--   The T construction uses the vertical h1 surjective universes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VerticalH1SurjectiveUniversesStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VerticalH1SurjectiveUniversesStatement.lean#L7-L8

import Mathlib
import Definitions.hex_8c.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalH1SurjectiveUniverses
import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_97.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalH1SurjectiveUniversesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.CxCoh
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.vertical_h1_surjective_universes : VertHas.{1,1} (fun m ↦ Function.Surjective m.h1) ∧ VertHas.{1,0} (fun m ↦ Function.Surjective m.h1) ∧ VertHas.{0,0} (fun m ↦ Function.Surjective m.h1) := by sorry
