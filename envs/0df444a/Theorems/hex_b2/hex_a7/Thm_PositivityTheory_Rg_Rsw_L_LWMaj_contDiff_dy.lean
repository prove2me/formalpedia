-- Prove2me | Theorems.hex_b2.hex_a7.Thm_PositivityTheory_Rg_Rsw_L_LWMaj_contDiff_dy
-- name    : PositivityTheory.Rg.Rsw.L.LWMaj.contDiff_dy
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T23:42:12.238898+00:00
-- url     : https://prove2.me/theorems/b2a7d532-d931-5230-af09-a00a52003b51
-- title:
--   LWMaj: cont Diff dy
-- statement:
--   The LWMaj construction uses the cont Diff dy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LWMajA.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LWMajA.lean#L35-L37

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

theorem PositivityTheory.Rg.Rsw.L.LWMaj.contDiff_dy (ρ : ContDiffBump (0 : Z)) (j : ℕ) {n : ℕ∞} : ContDiff ℝ n (dy ρ j) := by sorry
