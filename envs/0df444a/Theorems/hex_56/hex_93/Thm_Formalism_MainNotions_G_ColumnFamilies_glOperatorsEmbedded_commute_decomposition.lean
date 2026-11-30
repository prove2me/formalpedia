-- Prove2me | Theorems.hex_56.hex_93.Thm_Formalism_MainNotions_G_ColumnFamilies_glOperatorsEmbedded_commute_decomposition
-- name    : Formalism.MainNotions.G.ColumnFamilies.glOperatorsEmbedded_commute_decomposition
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:29:25.891174+00:00
-- url     : https://prove2.me/theorems/5693b276-0b95-5694-8afe-74cdbbe81f5b
-- title:
--   Column Families: gl Operators Embedded commute decomposition
-- statement:
--   The Column Families construction uses the gl Operators Embedded commute decomposition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/DominantOfIsHighestWeightVectorPolynomial.lean#L290-L300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/DominantOfIsHighestWeightVectorPolynomial.lean#L290-L300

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

theorem Formalism.MainNotions.G.ColumnFamilies.glOperatorsEmbedded_commute_decomposition {F : Type} [Field F] {N m m' k : ℕ} (LL : Letters (Fin N)) (S S' : Set (Fin N))
    (e : Fin m → Fin k) (e' : Fin m' → Fin k)
    (pr : (Fin m → ℤ) → Module.End F (MvPolynomial (Fin N × Fin k) F))
    (pr' : (Fin m' → ℤ) → Module.End F (MvPolynomial (Fin N × Fin k) F))
    (sys : DecSys (isoSub (glOpsE F LL S e)) pr) (sys' : DecSys (isoSub (glOpsE F LL S' e')) pr')
    (hpres : ∀ c d mu, ∀ x ∈ isoSub (glOpsE F LL S e) mu, glOpsE F LL S' e' c d x ∈ isoSub (glOpsE F LL S e) mu)
    (a : Fin m → ℤ) (b : Fin m' → ℤ) : pr a * pr' b = pr' b * pr a := by sorry
