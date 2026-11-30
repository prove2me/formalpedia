-- Prove2me | Theorems.hex_a1.hex_bc.Thm_Formalism_MainNotions_G_GLWeightTheory_v2con_bracket
-- name    : Formalism.MainNotions.G.GLWeightTheory.v2con_bracket
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:38:57.418608+00:00
-- url     : https://prove2.me/theorems/a1bc2f85-570e-59eb-b9de-17ae361a22f0
-- title:
--   GLWeight Theory: v2con bracket
-- statement:
--   The GLWeight Theory construction uses the v2con bracket property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/PolynomialOperatorsGlRelations.lean#L11-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/PolynomialOperatorsGlRelations.lean#L11-L35

import Definitions.hex_49.hex_ae.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_V2conSumApply
import Definitions.hex_2c.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PolynomialOperatorsGlRelations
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

theorem Formalism.MainNotions.G.GLWeightTheory.v2con_bracket {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {n : ℕ} (LL : Letters ι) (S : Set ι)
    (a b c d : Fin n) :
    ⁅letterPolarizationDerivation R LL S a b, letterPolarizationDerivation R LL S c d⁆ =
      (if b = c then letterPolarizationDerivation R LL S a d else 0) - (if d = a then letterPolarizationDerivation R LL S c b else 0) := by sorry
