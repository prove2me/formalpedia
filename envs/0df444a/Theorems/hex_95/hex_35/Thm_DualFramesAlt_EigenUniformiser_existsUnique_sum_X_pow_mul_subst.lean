-- Prove2me | Theorems.hex_95.hex_35.Thm_DualFramesAlt_EigenUniformiser_existsUnique_sum_X_pow_mul_subst
-- name    : DualFramesAlt.EigenUniformiser.existsUnique_sum_X_pow_mul_subst
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:08:22.382852+00:00
-- url     : https://prove2.me/theorems/95354836-573f-4a93-a85a-76edd0b71209
-- title:
--   Eigen Uniformiser: exists Unique sum X pow mul subst
-- statement:
--   The Eigen Uniformiser construction uses the exists Unique sum X pow mul subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/DvdOfCoeffSubstXPowNeZero.lean#L182-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/DvdOfCoeffSubstXPowNeZero.lean#L182-L196

import Mathlib
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdOfCoeffSubstXPowNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.EigenUniformiser
open PowerSeries
variable {O : Type*} [CommRing O]

theorem DualFramesAlt.EigenUniformiser.existsUnique_sum_X_pow_mul_subst {s : ℕ} (hs : s ≠ 0) (g : PowerSeries O) :
    ∃! a : Fin s → PowerSeries O,
      g = ∑ i : Fin s, X ^ (i : ℕ) * PowerSeries.subst (X ^ s : PowerSeries O) (a i) := by sorry
