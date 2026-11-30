-- Prove2me | Theorems.hex_81.hex_1b.Thm_Formalism_MainNotions_PlaneGram_br_proj_iff
-- name    : Formalism.MainNotions.PlaneGram.br_proj_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:33:36.656615+00:00
-- url     : https://prove2.me/theorems/811b9a56-fd53-5ffc-8b1a-9c6a04bd2a03
-- title:
--   Plane Gram: br proj iff
-- statement:
--   The Plane Gram construction uses the br proj iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/SecondValuationOfAdmitted.lean#L138-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/SecondValuationOfAdmitted.lean#L138-L154

import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Definitions.hex_86.hex_6a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_SecondValuationOfAdmitted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
open Formalism.MainNotions.G
variable {K : Type} [Field K]

theorem Formalism.MainNotions.PlaneGram.br_proj_iff {L : Type} [DecidableEq L] {r : ℕ} [NeZero r] (sg : L → Bool) (S : Finset L) (d : L → ℕ)
    (th : ℤ) (π : MvPolynomial (L × Fin r) K →ₗ[K] MvPolynomial (L × Fin r) K) :
    IsFockProj (K := K) d (Aset sg S th) π ↔
      Formalism.MainNotions.PlaneGramData.IsFockProj d (Formalism.MainNotions.PlaneGramData.AK (K := K) (r := r) (⟨sg⟩ : Letters L) (↑S : Set L) d th) π := by sorry
