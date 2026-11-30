-- Prove2me | Theorems.hex_c8.hex_36.Thm_Formalism_MainNotions_LemmaBAlt_SgW_supp
-- name    : Formalism.MainNotions.LemmaBAlt.SgW_supp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:14:39.404359+00:00
-- url     : https://prove2.me/theorems/c8360305-a4b3-53c1-9e02-2b746ef4747f
-- title:
--   Lemma BAlt: Sg W supp
-- statement:
--   The Lemma BAlt construction uses the Sg W supp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ColOKOfPath.lean#L131-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ColOKOfPath.lean#L131-L229

import Definitions.hex_2d.hex_5b.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftedColumnCongruence
import Definitions.hex_ca.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColOKOfPath
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {N r K : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.SgW_supp {R : Type} [CommRing R] (LL : LiftLetters (Fin N)) (mu : Fin (N + 1) → Fin (r + K) → ℤ) (c : ℤ)
    (H : ColOK LL mu c) (j : ℕ) (hj : j ≤ N) :
    ∀ J, SgW R LL mu c j J ≠ 0 →
      (1 ≤ c → J.card = colH (mu ⟨j, by omega⟩) c ∧
        (r ≤ colH (mu ⟨j, by omega⟩) c → ∀ a : Fin (r + K), a.val < r → a ∈ J) ∧
        (colH (mu ⟨j, by omega⟩) c ≤ r → ∀ a ∈ J, a.val < r)) ∧
      (¬ 1 ≤ c → ∀ a ∈ J, r ≤ a.val) := by sorry
