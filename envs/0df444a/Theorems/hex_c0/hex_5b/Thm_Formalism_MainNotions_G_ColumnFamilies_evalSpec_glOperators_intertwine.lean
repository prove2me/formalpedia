-- Prove2me | Theorems.hex_c0.hex_5b.Thm_Formalism_MainNotions_G_ColumnFamilies_evalSpec_glOperators_intertwine
-- name    : Formalism.MainNotions.G.ColumnFamilies.evalSpec_glOperators_intertwine
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:29:04.136446+00:00
-- url     : https://prove2.me/theorems/c05b809b-ed63-56b0-a820-d0a42894a61c
-- title:
--   Column Families: eval Spec gl Operators intertwine
-- statement:
--   The Column Families construction uses the eval Spec gl Operators intertwine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/DominantOfIsHighestWeightVectorPolynomial.lean#L222-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/DominantOfIsHighestWeightVectorPolynomial.lean#L222-L226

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
variable {F : Type} [Field F] [CharZero F] {N m k : ℕ} (LL : Letters (Fin N)) (S : Set (Fin N)) (e : Fin m → Fin k)

theorem Formalism.MainNotions.G.ColumnFamilies.evalSpec_glOperators_intertwine (dcd : Fin k → Option (Fin m)) (hd1 : ∀ a, dcd (e a) = some a)
    (hd2 : ∀ c a, dcd c = some a → c = e a) (y : Fin N × Fin k → F) (a b : Fin m)
    (x : MvPolynomial (Fin N × Fin k) F) :
    (Tev dcd y).toLinearMap (glOpsE F LL S e a b x) = glOps F m LL S a b ((Tev dcd y).toLinearMap x) := by sorry
