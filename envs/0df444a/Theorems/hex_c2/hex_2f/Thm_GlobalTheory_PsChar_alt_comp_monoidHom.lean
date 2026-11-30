-- Prove2me | Theorems.hex_c2.hex_2f.Thm_GlobalTheory_PsChar_alt_comp_monoidHom
-- name    : GlobalTheory.PsChar.alt_comp_monoidHom
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:08:48.286335+00:00
-- url     : https://prove2.me/theorems/c22fea2f-c0f4-4365-8c3f-22ca08e3cb94
-- title:
--   Ps Char: alt comp monoid Hom
-- statement:
--   The Ps Char construction uses the alt comp monoid Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLinearExtension.lean#L55-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLinearExtension.lean#L55-L69

import Mathlib
import Definitions.hex_ae.hex_23.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPsCharOne
import Definitions.hex_99.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLinearExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PsChar

theorem GlobalTheory.PsChar.alt_comp_monoidHom {M N A : Type*} [Monoid M] [Monoid N] [CommRing A] (f : M →* N)
    (T : N → A) :
    ∀ (n : ℕ) (x : Fin n → M), alt T n (fun i => f (x i)) = alt (fun g => T (f g)) n x
  := by sorry
