-- Prove2me | Theorems.hex_a7.hex_1f.Thm_Formalism_MainNotions_G_GLWeightTheory_v2con_coeff_diag
-- name    : Formalism.MainNotions.G.GLWeightTheory.v2con_coeff_diag
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:38:56.245134+00:00
-- url     : https://prove2.me/theorems/a71fd6d6-02f1-50dc-8365-701fbf9b66fc
-- title:
--   GLWeight Theory: v2con coeff diag
-- statement:
--   The GLWeight Theory construction uses the v2con coeff diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MonomialsAreWeightVectors.lean#L38-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MonomialsAreWeightVectors.lean#L38-L49

import Definitions.hex_2c.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PolynomialOperatorsGlRelations
import Definitions.hex_d2.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MonomialsAreWeightVectors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.GLWeightTheory.v2con_coeff_diag {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {n : ℕ} (LL : Letters ι) (S : Set ι)
    (a : Fin n) (x : MvPolynomial (ι × Fin n) R) (m : ι × Fin n →₀ ℕ) :
    coeff m (glAct R LL S a a x) = ((wtS LL S m a : ℤ) : R) * coeff m x := by sorry
