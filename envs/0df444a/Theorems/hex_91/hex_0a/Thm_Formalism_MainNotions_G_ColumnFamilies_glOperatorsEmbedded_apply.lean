-- Prove2me | Theorems.hex_91.hex_0a.Thm_Formalism_MainNotions_G_ColumnFamilies_glOperatorsEmbedded_apply
-- name    : Formalism.MainNotions.G.ColumnFamilies.glOperatorsEmbedded_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:29:27.385352+00:00
-- url     : https://prove2.me/theorems/910a7241-49e8-5610-b08b-36f8894c9c9d
-- title:
--   Column Families: gl Operators Embedded apply
-- statement:
--   The Column Families construction uses the gl Operators Embedded apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/DominantOfIsHighestWeightVectorPolynomial.lean#L92-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/DominantOfIsHighestWeightVectorPolynomial.lean#L92-L99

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
open Classical

theorem Formalism.MainNotions.G.ColumnFamilies.glOperatorsEmbedded_apply (a b : Fin m) (G : MvPolynomial (Fin N × Fin k) F) :
    glOpsE F LL S e a b G =
      ∑ l : Fin N, if l ∈ S then (if LL.vec l then X (l, e a) * pderiv (l, e b) G
        else -(X (l, e b) * pderiv (l, e a) G)) else 0 := by sorry
