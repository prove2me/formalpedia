-- Prove2me | Theorems.hex_8a.hex_17.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_Gd_peel
-- name    : Formalism.MainNotions.N.Ln34.LevelExpansions.Gd.peel
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:08:37.657005+00:00
-- url     : https://prove2.me/theorems/8a17c336-34dd-49d6-be89-d75a95eb4584
-- title:
--   Gd: peel
-- statement:
--   The Gd construction uses the peel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/PolyExpand.lean#L63-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/PolyExpand.lean#L63-L86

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

theorem Formalism.MainNotions.N.Ln34.LevelExpansions.Gd.peel (hF : Antitone F) {y u : PowerSeries LL} (hy : y = X * u) (hu : IsUnit u) (N : ℕ) :
    ∀ (h : ℤ) (A A' : ι → PowerSeries LL) (p : ι → ℕ → LL),
      (∀ j, A j = ∑ k ∈ range N, C (p j k) * y ^ k + y ^ N * A' j) → Gd F h A v →
      ∀ k < N, ∑ j, p j k • v j ∈ F (h - k) := by sorry
