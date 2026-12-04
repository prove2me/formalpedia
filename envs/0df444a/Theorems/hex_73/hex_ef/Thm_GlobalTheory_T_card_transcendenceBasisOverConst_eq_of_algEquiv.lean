-- Prove2me | Theorems.hex_73.hex_ef.Thm_GlobalTheory_T_card_transcendenceBasisOverConst_eq_of_algEquiv
-- name    : GlobalTheory.T.card_transcendenceBasisOverConst_eq_of_algEquiv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T14:27:53.467944+00:00
-- url     : https://prove2.me/theorems/73efa530-d816-569e-815b-f07b37c9668f
-- title:
--   T: card transcendence Basis Over Const eq of alg Equiv
-- statement:
--   The T construction uses the card transcendence Basis Over Const eq of alg Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardTranscendenceBasisOverConstEqOfAlgEquivStatement.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardTranscendenceBasisOverConstEqOfAlgEquivStatement.lean#L13-L16

import Mathlib
import Definitions.hex_f1.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardTranscendenceBasisOverConstEqOfAlgEquiv
import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_bd.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocalization
import Definitions.hex_39.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardTranscendenceBasisOverConstEqOfAlgEquivStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.card_transcendenceBasisOverConst_eq_of_algEquiv : ∀ {K κ : Type} [Field K] [Field κ] [Algebra ℂ K] [Algebra ℂ κ] (e : K ≃ₐ[ℂ] κ)
  (n k : ℕ) (x : Fin n → K) (z : Fin k → κ),
  TrBasis (algebraMap ℂ K) x → TrBasis (algebraMap ℂ κ) z → n = k := by sorry
