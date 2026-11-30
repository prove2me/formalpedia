-- Prove2me | Theorems.hex_67.hex_a5.Thm_Formalism_MainNotions_G_ColumnFamilies_glAct_commute_of_disjoint
-- name    : Formalism.MainNotions.G.ColumnFamilies.glAct_commute_of_disjoint
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:34:27.997536+00:00
-- url     : https://prove2.me/theorems/67a594f8-a717-5722-8642-477adfd37cd1
-- title:
--   Column Families: gl Act commute of disjoint
-- statement:
--   The Column Families construction uses the gl Act commute of disjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/LiePolarizationDerEqZeroOfDisjoint.lean#L223-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/LiePolarizationDerEqZeroOfDisjoint.lean#L223-L243

import Definitions.hex_d9.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LowerSetTypesSpan
import Definitions.hex_f9.hex_68.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_AdmissibleWordBasis
import Definitions.hex_bd.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_GeneratedWeightLemmaOfReducibility
import Definitions.hex_12.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightConditionFromIntegralForm
import Definitions.hex_c1.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ContravariantOrthogonalityHolds
import Definitions.hex_7c.hex_66.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectorSelfAdjoint
import Definitions.hex_d0.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LiePolarizationDerEqZeroOfDisjoint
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints
variable {F : Type} [Field F] {N : ℕ} (LL : Letters (Fin N)) {n : ℕ}

theorem Formalism.MainNotions.G.ColumnFamilies.glAct_commute_of_disjoint (S T : Set (Fin N)) (hd : ∀ l, l ∈ S → l ∉ T) (a b c d : Fin n)
    (G : MvPolynomial (Fin N × Fin n) F) :
    glAct F LL S a b (glAct F LL T c d G) = glAct F LL T c d (glAct F LL S a b G) := by sorry
