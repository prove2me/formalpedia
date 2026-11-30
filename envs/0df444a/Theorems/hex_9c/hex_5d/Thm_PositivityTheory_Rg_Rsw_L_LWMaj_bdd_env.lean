-- Prove2me | Theorems.hex_9c.hex_5d.Thm_PositivityTheory_Rg_Rsw_L_LWMaj_bdd_env
-- name    : PositivityTheory.Rg.Rsw.L.LWMaj.bdd_env
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:50:21.103074+00:00
-- url     : https://prove2.me/theorems/9c5dd8fa-32a8-476d-8e71-c706bcae9ada
-- title:
--   LWMaj: bdd env
-- statement:
--   The LWMaj construction uses the bdd env property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LWMajA.lean#L92-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LWMajA.lean#L92-L95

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
variable {Z : Type} [NormedAddCommGroup Z]
variable {S : Set (Z → ℂ)} {B : ℕ → ℝ}

theorem PositivityTheory.Rg.Rsw.L.LWMaj.bdd_env (hB : ∀ N, ∀ u ∈ S, ∀ z, (1 + ‖z‖) ^ N * ‖u z‖ ≤ B N) (j : ℕ) : BddAbove (env S j) := by sorry
