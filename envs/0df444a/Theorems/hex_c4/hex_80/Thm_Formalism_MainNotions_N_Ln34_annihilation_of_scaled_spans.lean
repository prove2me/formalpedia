-- Prove2me | Theorems.hex_c4.hex_80.Thm_Formalism_MainNotions_N_Ln34_annihilation_of_scaled_spans
-- name    : Formalism.MainNotions.N.Ln34.annihilation_of_scaled_spans
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:31:51.653454+00:00
-- url     : https://prove2.me/theorems/c480733d-e639-5649-9125-93939c7f8e5c
-- title:
--   Ln34: annihilation of scaled spans
-- statement:
--   The Ln34 construction uses the annihilation of scaled spans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/MixedPositionHypothesis.lean#L81-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/MixedPositionHypothesis.lean#L81-L101

import Definitions.hex_97.hex_91.Def_Formalism_SharpRestriction_LevelLetterCocycles_LamPS
import Definitions.hex_c4.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_MixedPositionHypothesis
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

theorem Formalism.MainNotions.N.Ln34.annihilation_of_scaled_spans {O M ι : Type} [CommRing O] [AddCommGroup M] [Module O M] [Fintype ι] [DecidableEq M]
    (J : ι → Submodule O M) (B Im : Submodule O M) (s : ι → Finset M) (hB : B ≤ Im) (a b : ℕ) (p : M)
    (hp : a • p ∈ (⨆ c, J c) ⊔ B) (hU : ∀ c, ∀ x ∈ J c, b • x ∈ Im ⊔ Submodule.span O (s c : Set M)) :
    b • a • p ∈ Submodule.span O ((Finset.univ.biUnion s : Finset M) : Set M) ⊔ Im := by sorry
