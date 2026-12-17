-- Prove2me | Theorems.hex_b0.hex_e3.Thm_GlobalTheory_BlockPoint_SymPrim_exists_primitive_symm
-- name    : GlobalTheory.BlockPoint.SymPrim.exists_primitive_symm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:41:51.090816+00:00
-- url     : https://prove2.me/theorems/b0e3e25f-e93b-58b0-b731-70a2b4fe0de1
-- title:
--   Sym Prim: exists primitive symm
-- statement:
--   The Sym Prim construction uses the exists primitive symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SwapPolynomialHomogeneous.lean#L165-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SwapPolynomialHomogeneous.lean#L165-L191

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_16.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OddHarmZero
import Definitions.hex_2c.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapPolynomialHomogeneous
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_swap
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_SqZero_IsAway_swap
import Theorems.hex_fe.hex_67.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_hsym
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.CovTest GlobalTheory.ArInt GlobalTheory.BlockPoint
open GlobalTheory GlobalTheory.BlockPoint GlobalTheory.BlockPoint.SymPrim
variable {κ : Type} [DecidableEq κ]

theorem GlobalTheory.BlockPoint.SymPrim.exists_primitive_symm (κ : Type) [Fintype κ] [DecidableEq κ] (x y : κ) (hxy : x ≠ y)
    (φ ψ : MvPolynomial κ ℝ →ₗ[ℝ] ℝ) (N : ℕ)
    (h : ∀ (k d : ℕ) (M : MvPolynomial κ ℝ), M.IsHomogeneous d → 2 * k + d = N →
      φ ((MvPolynomial.X y - MvPolynomial.X x) ^ (2 * k) * mid x y M) =
        1 / (2 * (2 * (k : ℝ) + 1)) * ψ ((MvPolynomial.X y - MvPolynomial.X x) ^ (2 * k + 1) * mid x y M))
    (g : MvPolynomial κ ℝ) (hg : g.IsHomogeneous N) (hsym : MvPolynomial.rename (Equiv.swap x y) g = g) :
    ∃ J : MvPolynomial κ ℝ, J.IsHomogeneous (N + 1) ∧ MvPolynomial.pderiv y J - MvPolynomial.pderiv x J = g ∧
      φ g = ψ J := by sorry
