-- Prove2me | Theorems.hex_8a.hex_94.Thm_PositivityTheory_Affgl_TopEig_cap_mem
-- name    : PositivityTheory.Affgl.TopEig.cap_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:07:40.098166+00:00
-- url     : https://prove2.me/theorems/8a947d18-cb5e-5c08-af7d-0b4f8c925582
-- title:
--   Top Eig: cap mem
-- statement:
--   The Top Eig construction uses the cap mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/AffineGLForms/TopEig.lean#L12-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/AffineGLForms/TopEig.lean#L12-L12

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

theorem PositivityTheory.Affgl.TopEig.cap_mem (τ : E →+* ℂ) (u : ℂ) : cap (a := a) τ u ∈ Zalg E a := by sorry
