-- Prove2me | Theorems.hex_b9.hex_5c.Thm_PositivityTheory_Rg_Rsw_L_LWMaj_exists_bound_iteratedFDeriv
-- name    : PositivityTheory.Rg.Rsw.L.LWMaj.exists_bound_iteratedFDeriv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T04:31:22.83794+00:00
-- url     : https://prove2.me/theorems/b95c3aa3-41cf-43e7-8f2f-65885630d572
-- title:
--   LWMaj: exists bound iterated FDeriv
-- statement:
--   The LWMaj construction uses the exists bound iterated FDeriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LWMajA.lean#L49-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LWMajA.lean#L49-L53

import Mathlib
import Definitions.hex_0c.hex_e9.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LWMajA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LWMaj
open Metric
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

theorem PositivityTheory.Rg.Rsw.L.LWMaj.exists_bound_iteratedFDeriv (ρ : ContDiffBump (0 : Z)) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖iteratedFDeriv ℝ k ρ x‖ ≤ M := by sorry
