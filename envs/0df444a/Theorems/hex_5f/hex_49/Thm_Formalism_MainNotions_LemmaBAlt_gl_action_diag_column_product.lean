-- Prove2me | Theorems.hex_5f.hex_49.Thm_Formalism_MainNotions_LemmaBAlt_gl_action_diag_column_product
-- name    : Formalism.MainNotions.LemmaBAlt.gl_action_diag_column_product
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:14:59.028214+00:00
-- url     : https://prove2.me/theorems/5f49f538-cc52-5158-bf8f-1d0131fbeffd
-- title:
--   Lemma BAlt: gl action diag column product
-- statement:
--   The Lemma BAlt construction uses the gl action diag column product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L887-L896
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L887-L896

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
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
variable {N n : ℕ} (LL : Letters (Fin N))

theorem Formalism.MainNotions.LemmaBAlt.gl_action_diag_column_product {B : Fin N → ℕ} (Pa : PPath n N LL B) (a : Fin n) (I : ℤ → Finset (Fin n)) (s : Finset ℤ) :
    glAct ℤ LL Set.univ a a (∏ c ∈ s, Kcol ℤ Pa.mu c N (I c)) =
      (∑ c ∈ s, (if 1 ≤ c then (if a ∈ I c then (1 : ℤ) else 0) else (if a ∈ I c then -1 else 0))) •
        ∏ c ∈ s, Kcol ℤ Pa.mu c N (I c) := by sorry
