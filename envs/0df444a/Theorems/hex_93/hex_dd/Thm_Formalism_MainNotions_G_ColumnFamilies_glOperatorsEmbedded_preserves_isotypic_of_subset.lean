-- Prove2me | Theorems.hex_93.hex_dd.Thm_Formalism_MainNotions_G_ColumnFamilies_glOperatorsEmbedded_preserves_isotypic_of_subset
-- name    : Formalism.MainNotions.G.ColumnFamilies.glOperatorsEmbedded_preserves_isotypic_of_subset
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:30:11.538496+00:00
-- url     : https://prove2.me/theorems/93dd3a1f-e247-555b-a8cd-50209f74e6a6
-- title:
--   Column Families: gl Operators Embedded preserves isotypic of subset
-- statement:
--   The Column Families construction uses the gl Operators Embedded preserves isotypic of subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/DominantOfIsHighestWeightVectorPolynomial.lean#L302-L308
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/DominantOfIsHighestWeightVectorPolynomial.lean#L302-L308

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

theorem Formalism.MainNotions.G.ColumnFamilies.glOperatorsEmbedded_preserves_isotypic_of_subset {F : Type} [Field F] {N m k : ℕ} (LL : Letters (Fin N)) (S S' : Set (Fin N)) (h : S ⊆ S')
    (e : Fin m → Fin k) (c d : Fin m) (mu : Fin m → ℤ) (x : MvPolynomial (Fin N × Fin k) F)
    (hx : x ∈ isoSub (glOpsE F LL S e) mu) : glOpsE F LL S' e c d x ∈ isoSub (glOpsE F LL S e) mu := by sorry
