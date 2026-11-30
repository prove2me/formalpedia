-- Prove2me | Theorems.hex_4a.hex_70.Thm_Formalism_MainNotions_LemmaBAlt_KKstate_eq
-- name    : Formalism.MainNotions.LemmaBAlt.KKstate_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:14:27.667294+00:00
-- url     : https://prove2.me/theorems/4a70739b-c7cc-50ac-b401-fa2b2cf95a4d
-- title:
--   Lemma BAlt: KKstate eq
-- statement:
--   The Lemma BAlt construction uses the KKstate eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ColumnKernelComponentsIntegral.lean#L61-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ColumnKernelComponentsIntegral.lean#L61-L69

import Definitions.hex_cb.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftSubstitutionCoeffDivisible
import Definitions.hex_0e.hex_b5.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColumnKernelComponentsIntegral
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

theorem Formalism.MainNotions.LemmaBAlt.KKstate_eq (LL : LiftLetters (Fin N)) (g : Matrix (Fin k) (Fin k) (WF p f)) (mu : Fin (N + 1) → Fin k → ℤ)
    (c : ℤ) (j : ℕ) :
    KKstate p f (O := O) LL g mu c j = KKs p (letG p f (O := O) LL g) LL.pos mu c j := by sorry
