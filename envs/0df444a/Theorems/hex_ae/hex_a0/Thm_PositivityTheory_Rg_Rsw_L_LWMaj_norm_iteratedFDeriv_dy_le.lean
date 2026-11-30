-- Prove2me | Theorems.hex_ae.hex_a0.Thm_PositivityTheory_Rg_Rsw_L_LWMaj_norm_iteratedFDeriv_dy_le
-- name    : PositivityTheory.Rg.Rsw.L.LWMaj.norm_iteratedFDeriv_dy_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T23:40:34.120732+00:00
-- url     : https://prove2.me/theorems/aea02d4b-5d3e-4c8d-970a-7bc010efcccc
-- title:
--   LWMaj: norm iterated FDeriv dy le
-- statement:
--   The LWMaj construction uses the norm iterated FDeriv dy le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LWMajA.lean#L39-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LWMajA.lean#L39-L47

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

theorem PositivityTheory.Rg.Rsw.L.LWMaj.norm_iteratedFDeriv_dy_le (ρ : ContDiffBump (0 : Z)) (j k : ℕ) (z : Z) :
    ‖iteratedFDeriv ℝ k (dy ρ j) z‖ ≤ ‖iteratedFDeriv ℝ k ρ (sc j z)‖ := by sorry
