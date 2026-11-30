-- Prove2me | Theorems.hex_51.hex_10.Thm_Formalism_MainNotions_G_ColumnFamilies_isotypicProj_commute_of_subset
-- name    : Formalism.MainNotions.G.ColumnFamilies.isotypicProj_commute_of_subset
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:30:18.635129+00:00
-- url     : https://prove2.me/theorems/51100048-ce87-5da9-a561-06c5b4742d87
-- title:
--   Column Families: isotypic Proj commute of subset
-- statement:
--   The Column Families construction uses the isotypic Proj commute of subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/LiePolarizationDerEqZeroOfDisjoint.lean#L247-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/LiePolarizationDerEqZeroOfDisjoint.lean#L247-L269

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
variable [CharZero F]

theorem Formalism.MainNotions.G.ColumnFamilies.isotypicProj_commute_of_subset (D : Formalism.BasicNotions.D7) (S S' : Set (Fin N)) (h : S ⊆ S') (lam lam' : Fin n → ℤ)
    (e e' : Module.End F (MvPolynomial (Fin N × Fin n) F)) (he : IsIsoProj (glOps F n LL S) lam e)
    (he' : IsIsoProj (glOps F n LL S') lam' e') : e * e' = e' * e := by sorry
