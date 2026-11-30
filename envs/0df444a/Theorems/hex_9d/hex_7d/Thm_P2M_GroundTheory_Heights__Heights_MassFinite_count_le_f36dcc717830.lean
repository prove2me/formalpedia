-- Prove2me | Theorems.hex_9d.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_MassFinite_count_le_f36dcc717830
-- name    : P2M_GroundTheory_Heights__Heights_MassFinite_count_le_f36dcc717830
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T03:48:10.16244+00:00
-- url     : https://prove2.me/theorems/9d7d19e8-2d46-5b85-a367-11b15416728e
-- title:
--   P2 M Ground Theory Heights  Heights Mass Finite count le f36dcc717830: P2 M Ground Theory Heights  Heights Mass Finite count le f36dcc717830
-- statement:
--   The P2 M Ground Theory Heights  Heights Mass Finite count le f36dcc717830 construction uses the P2 M Ground Theory Heights  Heights Mass Finite count le f36dcc717830 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PMassFinite.lean#L87-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PMassFinite.lean#L87-L112

import Mathlib
import Definitions.hex_6e.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_Statements
import Definitions.hex_b6.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StatementsArea
import Definitions.hex_34.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StLocalGraphMass
import Definitions.hex_8c.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PMassFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Matrix
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.MassFinite

theorem P2M_GroundTheory_Heights__Heights_MassFinite_count_le_f36dcc717830 {n d : ℕ} (J : Ideal (MvPolynomial (Fin n) ℂ)) (U : Matrix (Fin n) (Fin n) ℂ)
    (b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)))
    (hb : ∀ i (z : EuclideanSpace ℂ (Fin n)), inner ℂ (b i) z = ∑ j, U i j * z j)
    (I : Finset (Fin n)) (hI : I.card = d) (S : Set (EuclideanSpace ℂ (Fin n)))
    (hS : S ⊆ zeroSetEuc J) (N : ℕ)
    (hN : ∀ y, (ComplexSets.fibre J (U.submatrix (I.orderEmbOfFin hI) id) y).Finite ∧
      (ComplexSets.fibre J (U.submatrix (I.orderEmbOfFin hI) id) y).ncard ≤ N)
    (x : I → ℂ) : frameFibreCount b I S x ≤ N := by sorry

alias «GroundTheory».«Heights₂».«Heights».«MassFinite».«count_le» := P2M_GroundTheory_Heights__Heights_MassFinite_count_le_f36dcc717830
