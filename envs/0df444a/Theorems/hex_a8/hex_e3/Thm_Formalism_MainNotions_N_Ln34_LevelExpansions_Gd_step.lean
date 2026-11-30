-- Prove2me | Theorems.hex_a8.hex_e3.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_Gd_step
-- name    : Formalism.MainNotions.N.Ln34.LevelExpansions.Gd.step
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:09:39.759626+00:00
-- url     : https://prove2.me/theorems/a8e3fda1-87ee-41af-9dcb-0eb17ec49049
-- title:
--   Gd: step
-- statement:
--   The Gd construction uses the step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/PolyExpand.lean#L41-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/PolyExpand.lean#L41-L61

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

theorem Formalism.MainNotions.N.Ln34.LevelExpansions.Gd.step (hF : Antitone F) {y u : PowerSeries LL} (hy : y = X * u) (hu : IsUnit u)
    {o : ι → LL} {A' : ι → PowerSeries LL} (hA : ∀ j, A j = C (o j) + y * A' j) (H : Gd F h A v) :
    ∑ j, o j • v j ∈ F h ∧ Gd F (h - 1) A' v := by sorry
