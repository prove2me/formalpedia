-- Prove2me | Theorems.hex_83.hex_5d.Thm_CompanionTheory_WaveGrid_w_inCC
-- name    : CompanionTheory.WaveGrid.w_inCC
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T21:10:30.416491+00:00
-- url     : https://prove2.me/theorems/835d6595-d787-5296-97ee-6d3a4cf606de
-- title:
--   Wave Grid: w in CC
-- statement:
--   The Wave Grid construction uses the w in CC property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/EigStrOfMem.lean#L19-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/EigStrOfMem.lean#L19-L28

import Definitions.hex_77.hex_b2.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_KDecayOfGap
import Definitions.hex_45.hex_50.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_EigStrOfMem
import Theorems.hex_77.hex_95.Thm_CompanionTheory_LimBd_Main_gap_of_box
import Theorems.hex_6d.hex_e9.Thm_CompanionTheory_LimBd_Main_norm_capP_le
import Theorems.hex_93.hex_72.Thm_CompanionTheory_LimBd_Main_smul_mem_iSup
import Theorems.hex_67.hex_55.Thm_CompanionTheory_LimBd_Main_wsp_ckOn
import Theorems.hex_cb.hex_2c.Thm_CompanionTheory_LimBd_Main_wsp_eig
import Theorems.hex_e9.hex_56.Thm_CompanionTheory_LimBd_Main_wsp_inCC
import Theorems.hex_ef.hex_f5.Thm_CompanionTheory_LimBd_Main_wsp_orth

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
variable {k r : ℕ} {Wp Wq Wq' : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
  [NormedAddCommGroup Wq'] [InnerProductSpace ℂ Wq'] [FiniteDimensional ℂ Wq']
  {ε : Fin (2 * r + k + 1) → Bool} {μ : Fin (2 * r + k + 1) → ℝ}

theorem CompanionTheory.WaveGrid.w_inCC (hK : PI.KFinSmooth) (hC : CoefCC) {A h : ℝ} (hD : KDecay k r ε A h)
    (hg : PI.ZuckTensor.GapAtLeast ε μ h) {F : B.Mat k r → (Wq →L[ℂ] Wp)} (hF : F ∈ Wsp k r Wp Wq ε μ) (m : ℕ) :
    B.InCC A m F := by sorry
