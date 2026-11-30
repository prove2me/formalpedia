-- Prove2me | Theorems.hex_85.hex_64.Thm_Formalism_MainNotions_LemmaBAlt_lifted_column_multidegree
-- name    : Formalism.MainNotions.LemmaBAlt.lifted_column_multidegree
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:15:29.928145+00:00
-- url     : https://prove2.me/theorems/85646c9f-6e74-52cd-a03f-b8f59f68019d
-- title:
--   Lemma BAlt: lifted column multidegree
-- statement:
--   The Lemma BAlt construction uses the lifted column multidegree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/LiftedColumnMultidegree.lean#L282-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/LiftedColumnMultidegree.lean#L282-L290

import Definitions.hex_0e.hex_b5.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColumnKernelComponentsIntegral
import Definitions.hex_15.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftedColumnMultidegree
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
variable (p f : ℕ) [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p f) O] {N k : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.lifted_column_multidegree (LL : LiftLetters (Fin N)) (g : Matrix (Fin k) (Fin k) (WF p f)) (z : ℤ)
    (mu : Fin (N + 1) → Fin k → ℤ) (c : ℤ) (hmono : Monotone LL.pos) (hz : ∀ i, LL.pos i ≤ z)
    (J : Finset (Fin k)) (m : Fin N × Fin k →₀ ℕ) (hm : m ∈ (KKc p f (O := O) LL g z mu c J).support) (i : Fin N)
    (hi : IsUsed mu c i) : multideg m i = p ^ (z - LL.pos i).toNat := by sorry
