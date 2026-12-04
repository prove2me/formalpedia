-- Prove2me | Theorems.hex_52.hex_a1.Thm_GlobalTheory_HoweR_TensQuad_qop_atPl
-- name    : GlobalTheory.HoweR.TensQuad.qop_atPl
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:27:34.869485+00:00
-- url     : https://prove2.me/theorems/52a11901-fd15-50e0-bbd7-f4173628258c
-- title:
--   Tens Quad: qop at Pl
-- statement:
--   The Tens Quad construction uses the qop at Pl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlActionQuadraticRelationModuloPiTensorAtFactor.lean#L35-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlActionQuadraticRelationModuloPiTensorAtFactor.lean#L35-L38

import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_55.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlActionQuadraticRelationModuloPiTensorAtFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
open GlobalTheory GlobalTheory.HoweR GlobalTheory.HoweR.TensQuad
variable {T : Type} [Fintype T] [DecidableEq T] {V : T → Type} [∀ w, AddCommGroup (V w)] [∀ w, Module ℂ (V w)]

theorem GlobalTheory.HoweR.TensQuad.qop_atPl {ι : Type} [Fintype ι] [DecidableEq ι] (w : T) (F : ι → ι → Module.End ℂ (V w)) (α β : ℂ) (i j : ι) :
    qop (fun a b => atPl w (F a b)) α β i j = atPl w (qop F α β i j) := by sorry
