-- Prove2me | Theorems.hex_7a.hex_2b.Thm_Formalism_MainNotions_G_ColumnFamilies_glOperatorsEmbedded_locallyFinite
-- name    : Formalism.MainNotions.G.ColumnFamilies.glOperatorsEmbedded_locallyFinite
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:35:26.580542+00:00
-- url     : https://prove2.me/theorems/7a2b5e6d-d5ba-4491-aed5-f1f9d597fd00
-- title:
--   Column Families: gl Operators Embedded locally Finite
-- statement:
--   The Column Families construction uses the gl Operators Embedded locally Finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/DominantOfIsHighestWeightVectorPolynomial.lean#L161-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/DominantOfIsHighestWeightVectorPolynomial.lean#L161-L178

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
variable {F : Type} [Field F] {N m m' k : ℕ} (LL : Letters (Fin N)) (S T : Set (Fin N)) (e : Fin m → Fin k)
  (e' : Fin m' → Fin k)

theorem Formalism.MainNotions.G.ColumnFamilies.glOperatorsEmbedded_locallyFinite (x : MvPolynomial (Fin N × Fin k) F) :
    ∃ W : Submodule F (MvPolynomial (Fin N × Fin k) F), FiniteDimensional F W ∧ x ∈ W ∧
      ∀ a b, ∀ y ∈ W, glOpsE F LL S e a b y ∈ W := by sorry
