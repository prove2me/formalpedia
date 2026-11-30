-- Prove2me | Theorems.hex_95.hex_71.Thm_Formalism_MainNotions_LemmaBAlt_nomL_ne
-- name    : Formalism.MainNotions.LemmaBAlt.nomL_ne
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:16:28.691307+00:00
-- url     : https://prove2.me/theorems/9571f738-fba4-5818-a015-eccd8c887900
-- title:
--   Lemma BAlt: nom L ne
-- statement:
--   The Lemma BAlt construction uses the nom L ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ColOKOfPath.lean#L115-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ColOKOfPath.lean#L115-L119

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

theorem Formalism.MainNotions.LemmaBAlt.nomL_ne {R : Type} [CommRing R] (LL : LiftLetters (Fin N)) (mu : Fin (N + 1) → Fin (r + K) → ℤ) (c : ℤ)
    (i : Fin N) (m : Fin (r + K)) (h : nomL R LL mu c i m ≠ 0) : condUS LL i m ↔ IsCostly mu c i := by sorry
