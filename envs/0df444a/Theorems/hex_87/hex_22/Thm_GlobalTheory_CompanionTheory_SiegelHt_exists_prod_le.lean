-- Prove2me | Theorems.hex_87.hex_22.Thm_GlobalTheory_CompanionTheory_SiegelHt_exists_prod_le
-- name    : GlobalTheory.CompanionTheory.SiegelHt.exists_prod_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T06:37:36.134992+00:00
-- url     : https://prove2.me/theorems/87227931-8862-5815-ab66-25332baa66f7
-- title:
--   Siegel Ht: exists prod le
-- statement:
--   The Siegel Ht construction uses the exists prod le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspFormSiegelBound.lean#L164-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspFormSiegelBound.lean#L164-L199

import Mathlib
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_21.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SiegelWeilLagrangianTermsAbsTsumLeHeightPoly
import Definitions.hex_4a.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusElementActsOnFrameColumns
import Definitions.hex_8c.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusElementArchimedeanMatrixForm
import Definitions.hex_9d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelSetArchimedeanNormBound
import Definitions.hex_2f.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelDomainReduction
import Definitions.hex_fe.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspFormSiegelBound
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_03.hex_3d.Thm_GlobalTheory_Doubling_absE_apply
import Theorems.hex_ca.hex_41.Thm_GlobalTheory_Doubling_absE_inclR
import Theorems.hex_f7.hex_3d.Thm_GlobalTheory_Doubling_absEv_apply
import Theorems.hex_f4.hex_61.Thm_GlobalTheory_Doubling_absEw_eq_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR
open Formalism.UG (cT bc)
open IsDedekindDomain
open scoped TensorProduct NNReal ENNReal
set_option linter.unusedSectionVars false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelHt
open GlobalTheory.Doubling (absE absE_apply absEw_eq_sq absEv_apply absE_inclR unitInf unitFin finite_mulSupport_absEv)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.CompanionTheory.SiegelHt.exists_prod_le {σ : E →ₐ[F] E} (hσ : IsCMExt F E σ) {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ}
    {X Y : Matrix (Fin n) (Fin r) E} (hW : IsWittFrame σ J X Y) {c : ℝ} (hc : 0 < c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ minParOne σ J X, ∀ t ∈ cone r c, ∀ a, IsTorusElt σ J X Y t a →
      ∀ γ ∈ ratPts σ J, 1 + ∏ i, t i ≤ B * (height σ J (γ * p * a) : ℝ) ^ r := by sorry
