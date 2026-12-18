-- Prove2me | Theorems.hex_76.hex_a8.Thm_P2M_GlobalTheory_BlockPoint_alt_of_adj__2c8b6230cc59
-- name    : P2M_GlobalTheory_BlockPoint_alt_of_adj__2c8b6230cc59
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T02:58:27.483903+00:00
-- url     : https://prove2.me/theorems/76a8698b-5f70-585c-a51f-20d7b8b6e8f4
-- title:
--   P2 M Global Theory Block Point alt of adj  2c8b6230cc59: P2 M Global Theory Block Point alt of adj  2c8b6230cc59
-- statement:
--   The P2 M Global Theory Block Point alt of adj  2c8b6230cc59 construction uses the P2 M Global Theory Block Point alt of adj  2c8b6230cc59 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumPermApplyZero.lean#L40-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumPermApplyZero.lean#L40-L47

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
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_swap
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_SqZero_IsAway_swap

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

theorem P2M_GlobalTheory_BlockPoint_alt_of_adj__2c8b6230cc59 {n : ℕ} (ψ : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ)
    (h : ∀ i i' : Fin n, (i' : ℕ) = i + 1 → ∀ P, ψ (rename (Equiv.swap i i') P) = -ψ P)
    (σ : Equiv.Perm (Fin n)) (P : MvPolynomial (Fin n) ℝ) :
    ψ (rename σ P) = ((Equiv.Perm.sign σ : ℤ) : ℝ) * ψ P := by sorry

alias «GlobalTheory».«BlockPoint».«alt_of_adj'» := P2M_GlobalTheory_BlockPoint_alt_of_adj__2c8b6230cc59
