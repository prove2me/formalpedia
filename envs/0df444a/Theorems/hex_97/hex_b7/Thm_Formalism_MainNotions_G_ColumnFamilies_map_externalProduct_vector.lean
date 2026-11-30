-- Prove2me | Theorems.hex_97.hex_b7.Thm_Formalism_MainNotions_G_ColumnFamilies_map_externalProduct_vector
-- name    : Formalism.MainNotions.G.ColumnFamilies.map_externalProduct_vector
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:22:13.328143+00:00
-- url     : https://prove2.me/theorems/97b777fe-7f5d-52c0-b324-8886941affad
-- title:
--   Column Families: map external Product vector
-- statement:
--   The Column Families construction uses the map external Product vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/AdmissibleExternalProductOfHyps.lean#L72-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/AdmissibleExternalProductOfHyps.lean#L72-L75

import Definitions.hex_6a.hex_41.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_ExistsIsotypicDecomposition
import Definitions.hex_2d.hex_d7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_AdmissibleExternalProductOfHyps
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

theorem Formalism.MainNotions.G.ColumnFamilies.map_externalProduct_vector {O Kf : Type} [CommRing O] [CommRing Kf] (φ : O →+* Kf) {N : ℕ} (r K : ℕ) (LL : Letters (Fin N))
    (B : Fin N → ℕ) (x : PIdx r K LL B) : MvPolynomial.map φ (pvec O r K LL B x) = pvec Kf r K LL B x := by sorry
