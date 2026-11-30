-- Prove2me | Theorems.hex_61.hex_91.Thm_Formalism_MainNotions_G_ColumnFamilies_partialInverseOfEmbedding_apply_self
-- name    : Formalism.MainNotions.G.ColumnFamilies.partialInverseOfEmbedding_apply_self
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:30:23.705675+00:00
-- url     : https://prove2.me/theorems/61919447-37f5-5086-a855-660613d8b537
-- title:
--   Column Families: partial Inverse Of Embedding apply self
-- statement:
--   The Column Families construction uses the partial Inverse Of Embedding apply self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/DominantOfIsHighestWeightVectorPolynomial.lean#L200-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/DominantOfIsHighestWeightVectorPolynomial.lean#L200-L206

import Definitions.hex_20.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_GlOperatorsFormRepresentation
import Definitions.hex_d0.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LiePolarizationDerEqZeroOfDisjoint
import Definitions.hex_af.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_SubProjectorProductMemStrict
import Definitions.hex_85.hex_cb.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_DominantOfIsHighestWeightVectorPolynomial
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
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints Formalism.MainNotions.LemmaBAlt

theorem Formalism.MainNotions.G.ColumnFamilies.partialInverseOfEmbedding_apply_self {m k : ℕ} (e : Fin m → Fin k) (he : Function.Injective e) (a : Fin m) :
    partialInverseOfEmbedding e (e a) = some a := by sorry
