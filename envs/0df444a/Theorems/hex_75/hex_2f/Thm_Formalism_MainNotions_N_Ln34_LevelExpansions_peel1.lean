-- Prove2me | Theorems.hex_75.hex_2f.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_peel1
-- name    : Formalism.MainNotions.N.Ln34.LevelExpansions.peel1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:10:13.041016+00:00
-- url     : https://prove2.me/theorems/752fd333-9fdd-4587-994a-055f950c977a
-- title:
--   Level Expansions: peel1
-- statement:
--   The Level Expansions construction uses the peel1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/PolyExpand.lean#L138-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/PolyExpand.lean#L138-L147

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

theorem Formalism.MainNotions.N.Ln34.LevelExpansions.peel1 {y u : PowerSeries LL} (hy : y = X * u) (hu : IsUnit u) {N : ℕ} {A G : PowerSeries LL}
    {c : ℕ → LL} (hA : A = ∑ k ∈ range N, C (c k) * y ^ k + y ^ N * G)
    (h0 : ∀ i < N, coeff i A = 0) : ∀ k < N, c k = 0 := by sorry
