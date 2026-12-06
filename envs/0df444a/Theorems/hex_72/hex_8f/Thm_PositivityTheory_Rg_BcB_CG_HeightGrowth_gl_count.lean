-- Prove2me | Theorems.hex_72.hex_8f.Thm_PositivityTheory_Rg_BcB_CG_HeightGrowth_gl_count
-- name    : PositivityTheory.Rg.BcB.CG.HeightGrowth.gl_count
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:52:43.707601+00:00
-- url     : https://prove2.me/theorems/728ffa9e-df4a-5a06-abb5-c28f7f0a823d
-- title:
--   Height Growth: gl count
-- statement:
--   The Height Growth construction uses the gl count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PGrowth.lean#L260-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PGrowth.lean#L260-L293

import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_6f.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_OnlyIsotropic
import Definitions.hex_79.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_LeftInv
import Definitions.hex_bb.hex_94.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Counting
import Definitions.hex_dd.hex_b7.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PGrowth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.CG.HeightGrowth
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem PositivityTheory.Rg.BcB.CG.HeightGrowth.gl_count (n : ℕ) : ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ R : ℝ, 0 ≤ R →
    {γ : GL (Fin n) E | logSize (ratGL E n γ) ≤ R}.Finite ∧
    ({γ : GL (Fin n) E | logSize (ratGL E n γ) ≤ R}.ncard : ℝ) ≤ C * Real.exp (K * R) := by sorry
