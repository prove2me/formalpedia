-- Prove2me | Theorems.hex_b7.hex_5f.Thm_PositivityTheory_Affgl_TopEig_abs_cofin
-- name    : PositivityTheory.Affgl.TopEig.abs_cofin
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:07:35.148213+00:00
-- url     : https://prove2.me/theorems/b75fb9de-d67d-520c-8ace-1a19d6fa2ef6
-- title:
--   Top Eig: abs cofin
-- statement:
--   The Top Eig construction uses the abs cofin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/AffineGLForms/TopEig.lean#L14-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/AffineGLForms/TopEig.lean#L14-L45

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

theorem PositivityTheory.Affgl.TopEig.abs_cofin {A : Type} [Ring A] [Algebra ℂ A] (G J : Set A)
    (h : ∀ g ∈ G, ∃ r : ℂ, g - r • (1 : A) ∈ J) :
    ∀ z ∈ Algebra.adjoin ℂ G, z ∈ Submodule.span ℂ {(1 : A)} ⊔
      Submodule.span ℂ {y | ∃ x ∈ Algebra.adjoin ℂ G, ∃ j ∈ J, y = x * j} := by sorry
