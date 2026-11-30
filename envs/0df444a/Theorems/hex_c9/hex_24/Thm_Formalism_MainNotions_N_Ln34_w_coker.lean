-- Prove2me | Theorems.hex_c9.hex_24.Thm_Formalism_MainNotions_N_Ln34_w_coker
-- name    : Formalism.MainNotions.N.Ln34.w_coker
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:00:56.224053+00:00
-- url     : https://prove2.me/theorems/c9243068-057e-5625-992c-17d0183e446a
-- title:
--   Ln34: w coker
-- statement:
--   The Ln34 construction uses the w coker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/WLocal.lean#L79-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/WLocal.lean#L79-L143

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

theorem Formalism.MainNotions.N.Ln34.w_coker {R V : Type} [CommRing R] [IsDomain R] [AddCommGroup V] [Module R V]
    (γ ϖ : Module.End R V) (V₂ N' : Submodule R V) (a : ℕ) (c d : R)
    (hinj : Function.Injective ϖ) (hst : ∀ x ∈ N', ϖ x ∈ N') (hin : ∀ x ∈ V₂, (ϖ ^ a) x ∈ N')
    (hV : ∀ (i : ℕ), ∀ x ∈ V₂, ∃ y ∈ V₂, γ ((ϖ ^ i) x) - c ^ i • (ϖ ^ i) x = (ϖ ^ (i + 1)) y)
    (hN : ∀ (i : ℕ), ∀ x ∈ N', ∃ y ∈ N', γ ((ϖ ^ i) x) - c ^ i • (ϖ ^ i) x = (ϖ ^ (i + 1)) y)
    (hd : ∀ k ∈ Finset.range (2 * a), (∏ m ∈ (Finset.range (2 * a)).erase k, (c ^ k - c ^ m)) ∣ d)
    (hd0 : d ≠ 0) : ∀ x ∈ V₂, d • x ∈ N' := by sorry
