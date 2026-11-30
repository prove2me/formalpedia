-- Prove2me | Theorems.hex_92.hex_ea.Thm_DualFramesAlt_FrameAbs_frame_unique_of_eigenvalues
-- name    : DualFramesAlt.FrameAbs.frame_unique_of_eigenvalues
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:16:11.038826+00:00
-- url     : https://prove2.me/theorems/92ea557c-ab5c-586e-bd30-67ede888cb49
-- title:
--   Frame Abs: frame unique of eigenvalues
-- statement:
--   The Frame Abs construction uses the frame unique of eigenvalues property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FrameAbs.lean#L191-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FrameAbs.lean#L191-L218

import Mathlib
import Definitions.hex_db.hex_52.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaO
import Definitions.hex_aa.hex_be.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaJ
import Definitions.hex_88.hex_c4.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaI
import Definitions.hex_bb.hex_3f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaB
import Definitions.hex_8e.hex_16.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrameAbs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.FrameAbs
open Matrix
variable {A : Type*} [CommRing A] {d : ℕ}
variable {σ : A →+* A} {π : A} {ev : ℕ → A}

theorem DualFramesAlt.FrameAbs.frame_unique_of_eigenvalues {Γ : Matrix (Fin d) (Fin d) A}
    (hσ : ∀ a : A, σ a - a ∈ (Ideal.span {π} : Ideal A))
    (hΓ : MatIn (Ideal.span {π}) (Γ - 1)) (hπ : π ∈ nonZeroDivisors A)
    (hσπ : ∀ y : ℕ, σ (π ^ y) - (ev y + 1) * π ^ y ∈ (Ideal.span {π ^ (y + 1)} : Ideal A))
    (hnzd : ∀ (y : ℕ) (a : A), 1 ≤ y → ev y * a ∈ (Ideal.span {π} : Ideal A) →
      a ∈ (Ideal.span {π} : Ideal A))
    (M : ℕ) (hM : 1 ≤ M) (D : Matrix (Fin d) (Fin d) A) (h1 : MatIn (Ideal.span {π}) D)
    (h2 : MatIn (Ideal.span {π ^ M}) (Γ * D.map σ - D)) : MatIn (Ideal.span {π ^ M}) D := by sorry
