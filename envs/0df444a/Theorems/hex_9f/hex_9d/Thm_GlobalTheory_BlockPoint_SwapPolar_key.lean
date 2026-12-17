-- Prove2me | Theorems.hex_9f.hex_9d.Thm_GlobalTheory_BlockPoint_SwapPolar_key
-- name    : GlobalTheory.BlockPoint.SwapPolar.key
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:01:57.562934+00:00
-- url     : https://prove2.me/theorems/9f9d71d1-93cc-5603-81df-f8872f39ce8a
-- title:
--   Swap Polar: key
-- statement:
--   The Swap Polar construction uses the key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SwapPolynomialIdentity.lean#L51-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SwapPolynomialIdentity.lean#L51-L139

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_16.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OddHarmZero
import Definitions.hex_f5.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenericPointAsIdeal
import Definitions.hex_22.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapPolynomialIdentity
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_swap
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_SqZero_IsAway_swap
import Theorems.hex_05.hex_23.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_lin
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key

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
open GlobalTheory GlobalTheory.BlockPoint GlobalTheory.BlockPoint.SwapPolar
variable {κ : Type} [Fintype κ]

theorem GlobalTheory.BlockPoint.SwapPolar.key [DecidableEq κ] {x y : κ} (hxy : x ≠ y) (D : ℕ) (Φ Ψ : MvPolynomial κ ℝ →ₗ[ℝ] ℝ)
    (hs : ∀ n : κ → ℤ, Φ (lin (fun z => (n z : ℝ)) ^ (D + 1)) +
      Φ (lin (fun z => (n (Equiv.swap x y z) : ℝ)) ^ (D + 1)) = Ψ (swapPol swapG D x y n))
    (c : κ → ℤ) (k : ℕ) (hk : 2 * k ≤ D + 1) :
    Φ ((X y - X x) ^ (2 * k) * mid x y (lin fun z => (c z : ℝ)) ^ (D + 1 - 2 * k)) =
      oddHarm k * Ψ ((X y - X x) ^ (2 * k - 1) * mid x y (lin fun z => (c z : ℝ)) ^ (D + 1 - 2 * k)) := by sorry
