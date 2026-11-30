-- Prove2me | Theorems.hex_cc.hex_5a.Thm_Formalism_MainNotions_LemmaBAlt_twist_covector_letters_fun
-- name    : Formalism.MainNotions.LemmaBAlt.twist_covector_letters_fun
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:22:23.927104+00:00
-- url     : https://prove2.me/theorems/cc5ae52c-a303-405c-97fa-b8c336cc3c03
-- title:
--   Lemma BAlt: twist covector letters fun
-- statement:
--   The Lemma BAlt construction uses the twist covector letters fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L596-L602
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L596-L602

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

theorem Formalism.MainNotions.LemmaBAlt.twist_covector_letters_fun {l : Fin N} (hl : l ∈ S) (hv : ¬ LL.vec l = true) :
    (fun m => twistSub (R := ℤ) LL S jj (letVec (n := n) ℤ l m)) =
      fun m => letVec (GLLaurent ℤ n) l m + (laurentPower N n (-1) - 1) * twistColumnVector N jj m *
        ∑ b, twistRowVector N jj b * letVec (GLLaurent ℤ n) l b := by sorry
