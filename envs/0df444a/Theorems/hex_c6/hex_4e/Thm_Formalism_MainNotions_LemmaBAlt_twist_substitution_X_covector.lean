-- Prove2me | Theorems.hex_c6.hex_4e.Thm_Formalism_MainNotions_LemmaBAlt_twist_substitution_X_covector
-- name    : Formalism.MainNotions.LemmaBAlt.twist_substitution_X_covector
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:23:07.861833+00:00
-- url     : https://prove2.me/theorems/c64e2572-c3f6-57fd-878b-76f301a3d012
-- title:
--   Lemma BAlt: twist substitution X covector
-- statement:
--   The Lemma BAlt construction uses the twist substitution X covector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L576-L586
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L576-L586

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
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
open Formalism.MainNotions.G.GLWeightTheory
variable {N n : ℕ} (LL : Letters (Fin N)) (S : Set (Fin N)) (jj : Fin n)

theorem Formalism.MainNotions.LemmaBAlt.twist_substitution_X_covector {l : Fin N} (hl : l ∈ S) (hv : ¬ LL.vec l = true) (m : Fin n) :
    twistSub (R := ℤ) LL S jj (X (l, m)) =
      X (l, m) + (laurentPower N n (-1) - 1) * twistColumnVector N jj m * ∑ b, twistRowVector N jj b * X (l, b) := by sorry
