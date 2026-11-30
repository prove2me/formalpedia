-- Prove2me | Theorems.hex_af.hex_c5.Thm_Formalism_MainNotions_LiftingTheory_hstr_coord
-- name    : Formalism.MainNotions.LiftingTheory.hstr_coord
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:14:20.910577+00:00
-- url     : https://prove2.me/theorems/afc5e503-a6c9-5227-8bac-99199e66ed17
-- title:
--   Lifting Theory: hstr coord
-- statement:
--   The Lifting Theory construction uses the hstr coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L3339-L3366
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L3339-L3366

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory

theorem Formalism.MainNotions.LiftingTheory.hstr_coord {A M R ι : Type} [CommRing A] [AddCommGroup M] [Module A M] [CommRing R]
    (I : Ideal A) (I₀ : Ideal R) [IsAdicComplete I₀ R] (e : M ≃+ (ι → R))
    (h : ∀ (k : ℕ) (x : M), x ∈ (I ^ k • ⊤ : Submodule A M) ↔ ∀ κ, e x κ ∈ I₀ ^ k) :
    IsAdicComplete I M := by sorry
