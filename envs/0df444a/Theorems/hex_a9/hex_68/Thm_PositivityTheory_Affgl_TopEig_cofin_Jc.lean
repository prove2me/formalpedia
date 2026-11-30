-- Prove2me | Theorems.hex_a9.hex_68.Thm_PositivityTheory_Affgl_TopEig_cofin_Jc
-- name    : PositivityTheory.Affgl.TopEig.cofin_Jc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:07:39.906146+00:00
-- url     : https://prove2.me/theorems/a968423c-2c71-5212-bfdc-29f0fd74dc7b
-- title:
--   Top Eig: cofin Jc
-- statement:
--   The Top Eig construction uses the cofin Jc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/AffineGLForms/TopEig.lean#L47-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/AffineGLForms/TopEig.lean#L47-L53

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

theorem PositivityTheory.Affgl.TopEig.cofin_Jc (c : (E →+* ℂ) → ℂ → ℂ) : Cofin (Jc (a := a) c) := by sorry
