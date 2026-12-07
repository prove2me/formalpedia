-- Prove2me | Theorems.hex_b9.hex_60.Thm_CompanionTheory_WaveGrid_w_ffkb
-- name    : CompanionTheory.WaveGrid.w_ffkb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T21:11:18.217305+00:00
-- url     : https://prove2.me/theorems/b9607524-4f5e-5f87-8a03-95d20aeb0c66
-- title:
--   Wave Grid: w ffkb
-- statement:
--   The Wave Grid construction uses the w ffkb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/EigStrOfMem.lean#L60-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/EigStrOfMem.lean#L60-L67

import Definitions.hex_77.hex_b2.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_KDecayOfGap
import Definitions.hex_45.hex_50.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_EigStrOfMem
import Theorems.hex_77.hex_95.Thm_CompanionTheory_LimBd_Main_gap_of_box
import Theorems.hex_6d.hex_e9.Thm_CompanionTheory_LimBd_Main_norm_capP_le
import Theorems.hex_93.hex_72.Thm_CompanionTheory_LimBd_Main_smul_mem_iSup
import Theorems.hex_67.hex_55.Thm_CompanionTheory_LimBd_Main_wsp_ckOn
import Theorems.hex_cb.hex_2c.Thm_CompanionTheory_LimBd_Main_wsp_eig
import Theorems.hex_e9.hex_56.Thm_CompanionTheory_LimBd_Main_wsp_inCC
import Theorems.hex_ef.hex_f5.Thm_CompanionTheory_LimBd_Main_wsp_orth
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_61.hex_b0.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_GS_hcc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.WaveGrid
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP2 Formalism.FourierDecayAlt.P.CutBPEq Formalism.FourierDecayAlt.TBB Formalism.QuantumDeterminants
open CompanionTheory.LimBd.Main (GfPoly SpanPow CoefSmooth CoefCC CoefEig PhZero BetaInfZero ZuckT ZuckDualT Box KDecay Wsp
  Letters wsp_ckOn wsp_inCC wsp_eig wsp_orth smul_mem_iSup gap_of_box norm_capP_le)
open CompanionTheory.WaveGrid.Coef
variable {P : M.Par} {Wp Wq Wq' : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [NormedAddCommGroup Wq'] [InnerProductSpace ℂ Wq'] [FiniteDimensional ℂ Wp]
  [FiniteDimensional ℂ Wq] [FiniteDimensional ℂ Wq']

theorem CompanionTheory.WaveGrid.w_ffkb (hK : PI.KFinSmooth) (hS : CoefSmooth) (hE : CoefEig) (hB : SmoothKB)
    (p : KB.Pl P Wp Wq) {ε : Fin (2 * P.r + P.k + 1) → Bool} {μ : Fin (2 * P.r + P.k + 1) → ℝ}
    {f : B.Mat P.k P.r → (Wq →L[ℂ] Wp)} (hf : f ∈ Wsp P.k P.r Wp Wq ε μ) {A : ℝ}
    (hA : ∀ m, m ≤ CompanionTheory.JfS.NN P.k P.r → JF.TransportedAlt P.k P.r A m) (hcc : ∀ m : ℕ, B.InCC A m f) :
    B.JF p.T.base f ∈ FFKB p := by sorry
