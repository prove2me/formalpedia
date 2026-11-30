-- Prove2me | Theorems.hex_c2.hex_6e.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_mHat
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.vEqK_mHat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:27:28.764999+00:00
-- url     : https://prove2.me/theorems/c26ef360-c6fa-5507-a11d-25ded1b4e648
-- title:
--   Pf: v Eq K m Hat
-- statement:
--   The Pf construction uses the v Eq K m Hat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean#L550-L559
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean#L550-L559

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p)

theorem Formalism.MainNotions.FormalGroupSystem.Pf.vEqK_mHat (v : X.Pl) (u m : ℕ → X.G.Kf) (hu : ∀ l ∈ Icc 1 X.mm, X.vEqK (u l) 0)
    (hm : ∀ l ∈ Icc 1 X.mm, X.vEqK (m l) (X.vm v l)) : ∀ l ∈ Icc 1 X.mm, X.vEqK (mHat u m l) (X.vm v l) := by sorry
