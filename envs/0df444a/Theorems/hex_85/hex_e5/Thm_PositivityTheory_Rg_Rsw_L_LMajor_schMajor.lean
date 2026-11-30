-- Prove2me | Theorems.hex_85.hex_e5.Thm_PositivityTheory_Rg_Rsw_L_LMajor_schMajor
-- name    : PositivityTheory.Rg.Rsw.L.LMajor.schMajor
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:24:50.030554+00:00
-- url     : https://prove2.me/theorems/85e53c1d-24c5-4b36-b6ff-90abc9b800e1
-- title:
--   LMajor: sch Major
-- statement:
--   The LMajor construction uses the sch Major property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LMajorA.lean#L12-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LMajorA.lean#L12-L75

import Mathlib
import Definitions.hex_35.hex_b3.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LmajABumpDerivZero
import Definitions.hex_6c.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LmajASeq
import Definitions.hex_3e.hex_8c.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LMajorA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LMajor
open Metric
open scoped ContDiff

theorem PositivityTheory.Rg.Rsw.L.LMajor.schMajor {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {k : ℕ}
    (f : Fin k → SchwartzMap V ℂ) :
    ∃ F₀ : SchwartzMap V ℂ, (∀ y, 0 ≤ (F₀ y).re ∧ (F₀ y).im = 0) ∧
      ∀ ε : ℝ, 0 < ε → ∃ c : V → ℂ, c.HasTemperateGrowth ∧ HasCompactSupport c ∧
        ∀ i y, ‖f i y‖ * ‖1 - c y‖ ≤ ε * (F₀ y).re := by sorry
