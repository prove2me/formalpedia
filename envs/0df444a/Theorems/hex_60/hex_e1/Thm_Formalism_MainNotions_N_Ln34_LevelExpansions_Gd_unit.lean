-- Prove2me | Theorems.hex_60.hex_e1.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_Gd_unit
-- name    : Formalism.MainNotions.N.Ln34.LevelExpansions.Gd.unit
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:07:58.903303+00:00
-- url     : https://prove2.me/theorems/60e13ce0-ee59-4567-8879-454ac1614b12
-- title:
--   Gd: unit
-- statement:
--   The Gd construction uses the unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/PolyExpand.lean#L35-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/PolyExpand.lean#L35-L39

import Mathlib
import Definitions.hex_1a.hex_25.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_PolyExpand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.LevelExpansions
open PowerSeries Finset
variable {LL V : Type*} [Field LL] [AddCommGroup V] [Module LL V] {ι : Type*} [Fintype ι]
variable {F : ℤ → Submodule LL V} {h : ℤ} {A : ι → PowerSeries LL} {v : ι → V}

theorem Formalism.MainNotions.N.Ln34.LevelExpansions.Gd.unit (hF : Antitone F) {u : PowerSeries LL} (hu : IsUnit u)
    (H : Gd F h (fun j => u * A j) v) : Gd F h A v := by sorry
