-- Prove2me | Theorems.hex_88.hex_b1.Thm_Formalism_MainNotions_LemmaBAlt_gl_action_column_kernel
-- name    : Formalism.MainNotions.LemmaBAlt.gl_action_column_kernel
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:50:58.69128+00:00
-- url     : https://prove2.me/theorems/88b18b88-98d9-585e-939a-fe7179a0bcb3
-- title:
--   Lemma BAlt: gl action column kernel
-- statement:
--   The Lemma BAlt construction uses the gl action column kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L708-L781
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L708-L781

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
variable {R : Type*} [CommRing R] {N n : ℕ} (LL : Letters (Fin N))

theorem Formalism.MainNotions.LemmaBAlt.gl_action_column_kernel {B : Fin N → ℕ} (Pa : PPath n N LL B) (a b : Fin n) (c : ℤ) (j : ℕ) (J : Finset (Fin n)) :
    glAct R LL Set.univ a b (Kcol R Pa.mu c j J) = columnOperator _ a b c (Kcol R Pa.mu c j) J := by sorry
