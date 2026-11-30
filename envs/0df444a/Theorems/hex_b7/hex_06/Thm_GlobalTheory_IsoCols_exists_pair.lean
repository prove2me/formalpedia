-- Prove2me | Theorems.hex_b7.hex_06.Thm_GlobalTheory_IsoCols_exists_pair
-- name    : GlobalTheory.IsoCols.exists_pair
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:09:58.570784+00:00
-- url     : https://prove2.me/theorems/b706eea7-7c12-5ac5-aed2-e84f0ebc69f2
-- title:
--   Iso Cols: exists pair
-- statement:
--   The Iso Cols construction uses the exists pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNormEqNegOne.lean#L97-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNormEqNegOne.lean#L97-L153

import Mathlib
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
import Definitions.hex_bd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormEqNegOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.CharDepth GlobalTheory.FactorDepth
open GlobalTheory GlobalTheory.IsoCols

theorem GlobalTheory.IsoCols.exists_pair {R V : Type} [CommRing R] [IsDedekindDomain R] [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [IsAdicComplete (IsLocalRing.maximalIdeal V) V] (bar : R ≃+* R)
    (hbb : ∀ x, bar (bar x) = x) (φ : R →+* V) [((IsLocalRing.maximalIdeal V).comap φ).IsMaximal]
    [Finite (R ⧸ (IsLocalRing.maximalIdeal V).comap φ)] {y : R}
    (hy : y - bar y ∉ (IsLocalRing.maximalIdeal V).comap φ) {q : R} (hq : φ q ≠ 0) :
    ∃ α : V, ∀ N : ℕ, ∃ u a : R, (∃ z, φ u = 1 + φ q ^ N * z) ∧ (∃ z, φ a = α + φ q ^ N * z) ∧
      u * bar u + a * bar a ∈ Ideal.span {q ^ N} := by sorry
