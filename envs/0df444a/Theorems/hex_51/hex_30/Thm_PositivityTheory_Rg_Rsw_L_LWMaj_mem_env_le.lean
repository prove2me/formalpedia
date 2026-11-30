-- Prove2me | Theorems.hex_51.hex_30.Thm_PositivityTheory_Rg_Rsw_L_LWMaj_mem_env_le
-- name    : PositivityTheory.Rg.Rsw.L.LWMaj.mem_env_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:50:09.419228+00:00
-- url     : https://prove2.me/theorems/5130b130-4427-53ed-abb6-57d239548c09
-- title:
--   LWMaj: mem env le
-- statement:
--   The LWMaj construction uses the mem env le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LWMajA.lean#L75-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LWMajA.lean#L75-L90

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

theorem PositivityTheory.Rg.Rsw.L.LWMaj.mem_env_le (hB : ∀ N, ∀ u ∈ S, ∀ z, (1 + ‖z‖) ^ N * ‖u z‖ ≤ B N) (N j : ℕ) :
    ∀ r ∈ env S j, r * ((2 : ℝ) ^ j) ^ N ≤ 2 ^ N * max (B N) 0 := by sorry
