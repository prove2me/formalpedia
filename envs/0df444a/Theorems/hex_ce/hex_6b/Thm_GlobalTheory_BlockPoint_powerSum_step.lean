-- Prove2me | Theorems.hex_ce.hex_6b.Thm_GlobalTheory_BlockPoint_powerSum_step
-- name    : GlobalTheory.BlockPoint.powerSum_step
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T03:00:11.558499+00:00
-- url     : https://prove2.me/theorems/ce6b462a-9a74-5c3c-9c1b-506ddd8574fd
-- title:
--   Block Point: power Sum step
-- statement:
--   The Block Point construction uses the power Sum step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumPermApplyZero.lean#L175-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumPermApplyZero.lean#L175-L204

import Mathlib
import Definitions.hex_17.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AntisymmChernRootsMulFibrePoint
import Definitions.hex_21.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapIdentityFromRegularBase
import Definitions.hex_ac.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericDegreePullbackFormulaStatement
import Definitions.hex_49.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapSymmetricImpliesSwapFlag
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_d4.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfSwap2
import Definitions.hex_16.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OddHarmZero
import Definitions.hex_d5.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithCalcSwapRegularStatement
import Definitions.hex_2c.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapPolynomialIdentityStatement
import Definitions.hex_cb.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingFunctionalLowDegreeStatement
import Definitions.hex_fd.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapPolynomialHomogeneousStatement
import Definitions.hex_26.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingPderivDifferenceStatement
import Definitions.hex_31.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometricShiftOfIsometric
import Definitions.hex_5b.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumPermApplyZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt GlobalTheory.BlockPoint
open scoped Classical
set_option autoImplicit false
open GlobalTheory GlobalTheory.BlockPoint

theorem GlobalTheory.BlockPoint.powerSum_step {κ : Type} [Fintype κ] {x y : κ} (hxy : x ≠ y) (Φ Ψ : MvPolynomial κ ℝ →ₗ[ℝ] ℝ)
    (hΦ : ∀ (k : ℕ) (M : MvPolynomial κ ℝ), Φ ((X y - X x) ^ (2 * k) * mid x y M) =
      oddHarm k * Ψ ((X y - X x) ^ (2 * k - 1) * mid x y M)) (Q M : MvPolynomial κ ℝ) (hQ : mid x y Q = Q) (k : ℕ)
    (hlow : oddHarm k * Ψ ((∑ z, X z ^ 2) * Q * ((X y - X x) ^ (2 * k - 1) * mid x y M)) = 0) :
    Φ ((∑ z, X z ^ 2) * Q * ((X y - X x) ^ (2 * k) * mid x y M)) =
      1 / (2 * (2 * (k : ℝ) + 1)) * Ψ (Q * ((X y - X x) ^ (2 * k + 1) * mid x y M)) := by sorry
