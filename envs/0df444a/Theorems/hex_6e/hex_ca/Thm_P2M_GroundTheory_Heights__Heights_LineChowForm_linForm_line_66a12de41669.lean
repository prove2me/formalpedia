-- Prove2me | Theorems.hex_6e.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_LineChowForm_linForm_line_66a12de41669
-- name    : P2M_GroundTheory_Heights__Heights_LineChowForm_linForm_line_66a12de41669
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T23:45:22.81748+00:00
-- url     : https://prove2.me/theorems/6eca095b-4193-4dce-a9f3-85ddbe3d63a3
-- title:
--   P2 M Ground Theory Heights  Heights Line Chow Form lin Form line 66a12de41669: P2 M Ground Theory Heights  Heights Line Chow Form lin Form line 66a12de41669
-- statement:
--   The P2 M Ground Theory Heights  Heights Line Chow Form lin Form line 66a12de41669 construction uses the P2 M Ground Theory Heights  Heights Line Chow Form lin Form line 66a12de41669 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/LineInhabitant.lean#L197-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/LineInhabitant.lean#L197-L202

import Mathlib
import Definitions.hex_f0.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_Statements
import Definitions.hex_51.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LineInhabitant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.LineChowForm
variable {F : Type*} [Field F]
variable {F : Type*} [Field F]

theorem P2M_GroundTheory_Heights__Heights_LineChowForm_linForm_line_66a12de41669 : linForm (fun j : Fin 2 => if j = 0 then (1 : F) else 0) ∉
    (⊥ : Ideal (MvPolynomial (Fin 2) F)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LineChowForm».«linForm_line» := P2M_GroundTheory_Heights__Heights_LineChowForm_linForm_line_66a12de41669
