-- Prove2me | Theorems.hex_8d.hex_4a.Thm_P2M_GlobalTheory_multipliable_ofReal_re_of_complex__3dbea2ee2ca8
-- name    : P2M_GlobalTheory_multipliable_ofReal_re_of_complex__3dbea2ee2ca8
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:14:39.14453+00:00
-- url     : https://prove2.me/theorems/8d4a222c-739b-5501-8c3f-fbb99ae2663a
-- title:
--   P2 M Global Theory multipliable of Real re of complex  3dbea2ee2ca8: P2 M Global Theory multipliable of Real re of complex  3dbea2ee2ca8
-- statement:
--   The P2 M Global Theory multipliable of Real re of complex  3dbea2ee2ca8 construction uses the P2 M Global Theory multipliable of Real re of complex  3dbea2ee2ca8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MultipliableOfRealReOfComplex.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MultipliableOfRealReOfComplex.lean#L28-L29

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

theorem P2M_GlobalTheory_multipliable_ofReal_re_of_complex__3dbea2ee2ca8 : ∀ (ι : Type) (c : ι → ℂ), Multipliable c → (∀ i, (c i).im = 0 ∧ 0 ≤ (c i).re) → Multipliable (fun i => ENNReal.ofReal (c i).re) ∧ ∏' i, ENNReal.ofReal (c i).re = ENNReal.ofReal (∏' i, c i).re := by sorry

alias «GlobalTheory».«multipliable_ofReal_re_of_complex'» := P2M_GlobalTheory_multipliable_ofReal_re_of_complex__3dbea2ee2ca8
