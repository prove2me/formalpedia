-- Prove2me | Theorems.hex_67.hex_0e.Thm_GlobalTheory_multipliable_ofReal_re_of_complex
-- name    : GlobalTheory.multipliable_ofReal_re_of_complex
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:38:29.070676+00:00
-- url     : https://prove2.me/theorems/670eef1e-8df6-54a8-92ac-b41e73985628
-- title:
--   Global Theory: multipliable of Real re of complex
-- statement:
--   The Global Theory construction uses the multipliable of Real re of complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MultipliableOfRealReOfComplex.lean#L8-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MultipliableOfRealReOfComplex.lean#L8-L26

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_ec.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MultipliableOfRealReOfComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct ENNReal
open GlobalTheory

theorem GlobalTheory.multipliable_ofReal_re_of_complex (ι : Type) (c : ι → ℂ) (hc : Multipliable c)
    (hcr : ∀ i, (c i).im = 0 ∧ 0 ≤ (c i).re) :
    Multipliable (fun i => ENNReal.ofReal (c i).re) ∧
      ∏' i, ENNReal.ofReal (c i).re = ENNReal.ofReal (∏' i, c i).re := by sorry
