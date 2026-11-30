-- Prove2me | Theorems.hex_5b.hex_84.Thm_GlobalTheory_RepOver_map_el
-- name    : GlobalTheory.RepOver.map_el
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:53:03.869997+00:00
-- url     : https://prove2.me/theorems/5b84d0ae-8d36-51a9-98ab-f6893b6b1a53
-- title:
--   Rep Over: map el
-- statement:
--   The Rep Over construction uses the map el property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RepresentableOver.lean#L63-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RepresentableOver.lean#L63-L66

import Mathlib
import Definitions.hex_10.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WhiskerLeftEqLift
import Definitions.hex_21.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentableOfZariskiSheafOpenChartsLargeStatement
import Definitions.hex_23.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentableOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open GlobalTheory GlobalTheory.RepOver
variable {S : Scheme.{0}} (F : (Over S)ᵒᵖ ⥤ Type 1)

theorem GlobalTheory.RepOver.map_el {Y V : Over S} (a : Y ⟶ V) (v : F.obj (op V)) :
    (tot F).map a.left.op (el F v) = el F (F.map a.op v) := by sorry
