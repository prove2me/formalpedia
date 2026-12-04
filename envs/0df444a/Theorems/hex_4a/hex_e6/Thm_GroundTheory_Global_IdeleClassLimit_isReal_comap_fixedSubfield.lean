-- Prove2me | Theorems.hex_4a.hex_e6.Thm_GroundTheory_Global_IdeleClassLimit_isReal_comap_fixedSubfield
-- name    : GroundTheory.Global.IdeleClassLimit.isReal_comap_fixedSubfield
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:54:29.351695+00:00
-- url     : https://prove2.me/theorems/4ae60136-0da1-5be0-9ebc-eaca8a4b3a0a
-- title:
--   Idele Class Limit: is Real comap fixed Subfield
-- statement:
--   The Idele Class Limit construction uses the is Real comap fixed Subfield property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/RealPlaces.lean#L184-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/RealPlaces.lean#L184-L192

import Mathlib
import Definitions.hex_82.hex_7c.Def_GroundTheory_GlobalFields_GlobalReciprocity_NormSquare
import Definitions.hex_0c.hex_b8.Def_GroundTheory_GlobalFields_GlobalReciprocity_RealPlacesQuadratic
import Definitions.hex_aa.hex_d7.Def_GroundTheory_GlobalFields_NormResidueSymbol_Functorial
import Definitions.hex_b4.hex_58.Def_GroundTheory_GlobalFields_GlobalReciprocity_RealPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion IntermediateField
  GroundTheory.LocalField.Abstract IdeleGroup
open scoped GroundTheory.LocalField.Abstract ComplexConjugate NumberField.LiesOver
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.IdeleClassLimit
open FiniteSubfield
variable {K E : FiniteSubfield} [Fact (K ≤ E)] (τ : E.1 ≃ₐ[K.1] E.1)
variable {τ} (hτ : τ * τ = 1) {i : E.1} (hi : i * i = -1) (hτi : τ i = -i)
include hτ hi hτi
omit hτ hi hτi

theorem GroundTheory.Global.IdeleClassLimit.isReal_comap_fixedSubfield {w : InfinitePlace E.1}
    (hτw : ComplexEmbedding.IsConj w.embedding τ) :
    (w.comap (algebraMap (fixedSubfield τ).1 E.1)).IsReal := by sorry
