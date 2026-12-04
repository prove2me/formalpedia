-- Prove2me | Theorems.hex_63.hex_2f.Thm_GlobalTheory_CompanionTheory_CuspFinGL_Transl_isAutForm_rt_of_central
-- name    : GlobalTheory.CompanionTheory.CuspFinGL.Transl.isAutForm_rt_of_central
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:11:47.015811+00:00
-- url     : https://prove2.me/theorems/632f8670-0b21-570e-8f01-2a8c0c6203ad
-- title:
--   Transl: is Aut Form rt of central
-- statement:
--   The Transl construction uses the is Aut Form rt of central property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitCentreTranslatePreservesCuspSpace.lean#L22-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitCentreTranslatePreservesCuspSpace.lean#L22-L57

import Mathlib
import Definitions.hex_4f.hex_79.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_AffineGLForms_CuspInvariantsFinite_CuspInvFin
import Definitions.hex_b8.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommuteRtOfMemZalg
import Definitions.hex_1d.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitCentreTranslatePreservesCuspSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CuspFinGL GlobalTheory.CompanionTheory.CuspFinGL.Transl
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.CompanionTheory.CuspFinGL.Transl.isAutForm_rt_of_central {h : GA E a} (hc : ∀ g : GA E a, h * g = g * h) {φ : Sm E a}
    (hφ : IsAutForm φ) : IsAutForm (rt E a h φ) := by sorry
