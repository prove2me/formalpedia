-- Prove2me | Theorems.hex_98.hex_0b.Thm_Formalism_MainNotions_LemmaBAlt_column_kernel_fin_zero
-- name    : Formalism.MainNotions.LemmaBAlt.column_kernel_fin_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:18:07.576837+00:00
-- url     : https://prove2.me/theorems/980b95bb-a52a-47c1-ad2c-05306e94c65a
-- title:
--   Lemma BAlt: column kernel fin zero
-- statement:
--   The Lemma BAlt construction uses the column kernel fin zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L365-L373
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L365-L373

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

theorem Formalism.MainNotions.LemmaBAlt.column_kernel_fin_zero {R : Type*} [CommRing R] {N : ℕ} (mu : Fin (N + 1) → Fin 0 → ℤ) (c : ℤ) (j : ℕ)
    (J : Finset (Fin 0)) : Kcol R mu c j J = 1 := by sorry
