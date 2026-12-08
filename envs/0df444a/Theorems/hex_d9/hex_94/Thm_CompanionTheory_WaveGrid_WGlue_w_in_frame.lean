-- Prove2me | Theorems.hex_d9.hex_94.Thm_CompanionTheory_WaveGrid_WGlue_w_in_frame
-- name    : CompanionTheory.WaveGrid.WGlue.w_in_frame
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T00:21:24.832172+00:00
-- url     : https://prove2.me/theorems/d9946198-20b9-55e5-8f4a-e49925468d8b
-- title:
--   WGlue: w in frame
-- statement:
--   The WGlue construction uses the w in frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/WeightedUniformRotatedOfExpansion.lean#L218-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/WeightedUniformRotatedOfExpansion.lean#L218-L273

import Definitions.hex_40.hex_d9.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_TiedNum
import Definitions.hex_8c.hex_92.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_NormalizedMeasureScaling
import Definitions.hex_25.hex_d7.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_PowFourLeRpowNineHalves
import Definitions.hex_b8.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_TheoremBConstants
import Definitions.hex_e6.hex_e1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RatioInvLeFrameFactor
import Definitions.hex_d6.hex_07.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_WeightedUniformRotatedOfExpansion
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.WaveGrid CompanionTheory.WaveGrid.WGlue
open MeasureTheory Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.BesselShellMomentBounds Formalism.MainNotions.TheoremBConstants
  Formalism.MainNotions.BigCellDensity Formalism.L2.SG.Pf.BesselExpansion
open CompanionTheory.WaveGrid CompanionTheory.WaveGrid.Tied
open scoped ENNReal

theorem CompanionTheory.WaveGrid.WGlue.w_in_frame {D : D7} {Ch Cg Cgf Ca C : ℝ} (hFr : FrameBesselBound D Cgf 2) (H : WLoc1 D Ch Cg Ca C fun _ => True)
    (L : LocBessel D.R.k D.R.rS) (f : Mx D.R.k D.R.rS → (L.Wq →L[ℂ] L.Wp))
    (μsec : ℂ → Matrix (Fin (D.R.k + 1)) (Fin (D.R.k + 1)) ℂ) (ka b : ℝ) (hL : LocOk D Ch Cg L L.lam ka b ka)
    (hg4 : AllGaps L.lam (Cg * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 4)) (hgap : GapFr D Cgf L.ε L.lam) (hB1 : 1 ≤ b ^ Ch)
    (hf : IsKFinCoefH L.σ f) (hsec : IsSection D.R.k D.R.rS L.z L.z' μsec) (l : Fin (D.R.rS + 1)) (a : ℕ)
    (ha : (a : ℝ) ≤ Ca * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 3) (γ : Point ℂ (D.R.rS + 1))
    (hG : Gpt (Tz D.R.k D.R.rS L.z) (Tz D.R.k D.R.rS L.z') γ ≠ 0) :
    WIneq L f μsec γ (‖Dpt γ l‖ ^ (2 * a)) (((b ^ Ch) ^ (2 * D.R.rS + 2) ^ 2) ^ (2 * a) * (FrC D 2 ka *
      (b ^ (C * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 5) * max 1 (1 / (GsC D ka * Gpt (Tz D.R.k D.R.rS L.z) (Tz D.R.k D.R.rS L.z') γ)) ^
        (40 * (D.R.rS + 1) ^ 2)))) := by sorry
