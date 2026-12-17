-- Prove2me | Theorems.hex_a9.hex_51.Thm_GlobalTheory_BlockChTwoSum_sum_chTwo_blocks_eq_zero
-- name    : GlobalTheory.BlockChTwoSum.sum_chTwo_blocks_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:01:37.008727+00:00
-- url     : https://prove2.me/theorems/a951af8c-0a1a-59f2-9a13-81ce803c0c55
-- title:
--   Block Ch Two Sum: sum ch Two blocks eq zero
-- statement:
--   The Block Ch Two Sum construction uses the sum ch Two blocks eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockCurvaturePeriodFormula.lean#L74-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockCurvaturePeriodFormula.lean#L74-L93

import Mathlib
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtFormAdjEqNegSecondForm
import Definitions.hex_bb.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockModelPosFrameBound
import Definitions.hex_ae.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChTwoInvOfIsSymm
import Definitions.hex_4a.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChTwoBlockDiagonalSumStatement
import Definitions.hex_e4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChTwoImaginaryPartSymmetricZeroStatement
import Definitions.hex_dd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOnFderiv
import Definitions.hex_a7.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockCurvaturePeriodFormula
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology GlobalTheory.HermFrame
open scoped ComplexOrder
open GlobalTheory GlobalTheory.BlockChTwoSum
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

theorem GlobalTheory.BlockChTwoSum.sum_chTwo_blocks_eq_zero : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] {ι : Type} [Fintype ι] {μ : ι → ℕ} {g : ℕ} {W : Set E} {w : E} (Q : ∀ τ, E → Matrix (Fin (μ τ)) (Fin g) ℂ) (Z : E → Matrix (Fin g) (Fin g) ℂ) (κ : ι → ℝ) (H : ∀ τ, E → Matrix (Fin (μ τ)) (Fin (μ τ)) ℂ), IsOpen W → w ∈ W → (∀ τ i l, DifferentiableOn ℂ (fun z => Q τ z i l) W) → (∀ i k, DifferentiableOn ℂ (fun z => Z z i k) W) → (∀ z ∈ W, (Z z).IsSymm) → (∀ z ∈ W, ((Z z).map fun c => ((c.im : ℝ) : ℂ)).PosDef) → Fintype.card (Σ τ, Fin (μ τ)) = g → LinearIndependent ℂ (fun p : Σ τ, Fin (μ τ) => Q p.1 w p.2) → (∀ τ, 0 < κ τ) → (∀ z ∈ W, (∀ τ, H τ z = ((κ τ : ℝ) : ℂ) • (Q τ z * ((Z z).map fun c => ((c.im : ℝ) : ℂ))⁻¹ * (Q τ z)ᴴ)) ∧ ∀ τ τ', τ ≠ τ' → Q τ z * ((Z z).map fun c => ((c.im : ℝ) : ℂ))⁻¹ * (Q τ' z)ᴴ = 0) → (∀ τ, MContDiffAt 2 (H τ) w ∧ IsUnit (H τ w).det) ∧ ∀ ξ₁ η₁ ξ₂ η₂ : E, ∑ τ, chTwo (H τ) w ξ₁ η₁ ξ₂ η₂ = 0 := by sorry
