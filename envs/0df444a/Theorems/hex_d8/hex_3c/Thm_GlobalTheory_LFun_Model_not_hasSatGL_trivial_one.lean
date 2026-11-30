-- Prove2me | Theorems.hex_d8.hex_3c.Thm_GlobalTheory_LFun_Model_not_hasSatGL_trivial_one
-- name    : GlobalTheory.LFun.Model.not_hasSatGL_trivial_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:14:43.910868+00:00
-- url     : https://prove2.me/theorems/d83c5090-572d-5c9f-9f94-76c68c8275eb
-- title:
--   Model: not has Sat GL trivial one
-- statement:
--   The Model construction uses the not has Sat GL trivial one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NotHasParamOfSubsingleton.lean#L41-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NotHasParamOfSubsingleton.lean#L41-L53

import Mathlib
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_9b.hex_53.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotHasParamOfSubsingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun GlobalTheory.LFun.Model
open NumberField IsDedekindDomain Formalism.UG GlobalTheory.PRep GlobalTheory.AdelicU
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (bcParam)
variable {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) (n : ℕ)

theorem GlobalTheory.LFun.Model.not_hasSatGL_trivial_one :
    ¬ HasSatGL w (Representation.trivial ℂ (GL (Fin 2) (w.adicCompletion E)) ℂ) {1, 1} := by sorry
