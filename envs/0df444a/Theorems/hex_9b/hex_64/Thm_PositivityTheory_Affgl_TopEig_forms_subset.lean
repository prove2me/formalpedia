-- Prove2me | Theorems.hex_9b.hex_64.Thm_PositivityTheory_Affgl_TopEig_forms_subset
-- name    : PositivityTheory.Affgl.TopEig.forms_subset
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:07:35.118343+00:00
-- url     : https://prove2.me/theorems/9b64d667-a5ea-5afc-83c8-82a6096931f0
-- title:
--   Top Eig: forms subset
-- statement:
--   The Top Eig construction uses the forms subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/AffineGLForms/TopEig.lean#L55-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/AffineGLForms/TopEig.lean#L55-L61

import Definitions.hex_a8.hex_c7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_AffineGLForms_GenSpace
import Definitions.hex_71.hex_7e.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_AffineGLForms_TopEig
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl
open PositivityTheory PositivityTheory.Affgl PositivityTheory.Affgl.TopEig
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem PositivityTheory.Affgl.TopEig.forms_subset (L : Subgroup (GL (Fin a) (Af E))) {W : Type} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (Kinf E a) W) (c : (E →+* ℂ) → ℂ → ℂ) :
    GlobalTheory.Published.AutFinGL.forms L ρ c ⊆ genSpace L ρ (Jc c) := by sorry
