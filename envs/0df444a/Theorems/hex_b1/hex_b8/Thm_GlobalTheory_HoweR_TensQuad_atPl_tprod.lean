-- Prove2me | Theorems.hex_b1.hex_b8.Thm_GlobalTheory_HoweR_TensQuad_atPl_tprod
-- name    : GlobalTheory.HoweR.TensQuad.atPl_tprod
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:11:04.695879+00:00
-- url     : https://prove2.me/theorems/b1b8e0d8-085f-586c-9a4a-d645dbb278e4
-- title:
--   Tens Quad: at Pl tprod
-- statement:
--   The Tens Quad construction uses the at Pl tprod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlActionQuadraticRelationModuloPiTensorAtFactor.lean#L9-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlActionQuadraticRelationModuloPiTensorAtFactor.lean#L9-L16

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

theorem GlobalTheory.HoweR.TensQuad.atPl_tprod (w : T) (L : Module.End ℂ (V w)) (f : ∀ i, V i) :
    atPl w L (PiTensorProduct.tprod ℂ f) = PiTensorProduct.tprod ℂ (Function.update f w (L (f w))) := by sorry
