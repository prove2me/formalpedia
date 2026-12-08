-- Prove2me | Theorems.hex_8f.hex_d1.Thm_CompanionTheory_WaveGrid_WGlue_dpt_le
-- name    : CompanionTheory.WaveGrid.WGlue.dpt_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T00:21:30.707573+00:00
-- url     : https://prove2.me/theorems/8fd1f170-aea0-563c-9be7-221b18c0c597
-- title:
--   WGlue: dpt le
-- statement:
--   The WGlue construction uses the dpt le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/WeightedUniformRotatedOfExpansion.lean#L188-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/WeightedUniformRotatedOfExpansion.lean#L188-L216

import Definitions.hex_40.hex_d9.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_TiedNum
import Definitions.hex_8c.hex_92.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_NormalizedMeasureScaling
import Definitions.hex_25.hex_d7.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_PowFourLeRpowNineHalves
import Definitions.hex_b8.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_TheoremBConstants
import Definitions.hex_e6.hex_e1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RatioInvLeFrameFactor
import Definitions.hex_d6.hex_07.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_WeightedUniformRotatedOfExpansion
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2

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

theorem CompanionTheory.WaveGrid.WGlue.dpt_le {r : ℕ} {ka B : ℝ} (hka : 0 < ka) (h1 : ka ≤ B) (h2 : ka⁻¹ ≤ B) (hB : 1 ≤ B) (γ : Point ℂ (r + 1))
    (l : Fin (r + 1)) : ‖Dpt γ l‖ ≤ B ^ (2 * r + 2) ^ 2 *
      ‖Dpt (Formalism.MainNotions.FrameBoundFromBesselTorus.ptTr ka⁻¹ (ka ^ r) (inv_pos.2 hka) (pow_pos hka _) γ) l‖ := by sorry
