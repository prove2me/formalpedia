-- Prove2me | Theorems.hex_5f.hex_b3.Thm_Formalism_MainNotions_N_Ln34_w_div
-- name    : Formalism.MainNotions.N.Ln34.w_div
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:00:58.388837+00:00
-- url     : https://prove2.me/theorems/5fb33d52-c783-5177-a819-81f77b780916
-- title:
--   Ln34: w div
-- statement:
--   The Ln34 construction uses the w div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/WLocal.lean#L14-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/WLocal.lean#L14-L77

import Definitions.hex_4e.hex_75.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantUniformizer
import Definitions.hex_b8.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapCompZero
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_92.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GradNPfB
import Definitions.hex_37.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrobPiNPf
import Definitions.hex_1e.hex_f6.Def_Formalism_PadicSubsetSums_StableGradedCounts_ARCReuse
import Definitions.hex_d8.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_WLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules

theorem Formalism.MainNotions.N.Ln34.w_div {R : Type*} [CommRing R] (c L : R) (hc : IsUnit c) (l : ℕ) [Fact l.Prime]
    (hP : ∀ N : ℕ, ∃ b : R, L ^ (N + padicValNat l N.factorial) =
      b * ∏ y ∈ Finset.Ico 1 (N + 1), (c ^ y - 1))
    (a k : ℕ) (hk : k < 2 * a) :
    (∏ m ∈ (Finset.range (2 * a)).erase k, (c ^ k - c ^ m)) ∣
      L ^ (2 * a - 1 + padicValNat l (2 * a - 1).factorial) := by sorry
