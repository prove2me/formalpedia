-- Prove2me | Theorems.hex_70.hex_27.Thm_Formalism_L2_SG_Pf_BesselExpansion_frames_factor_le
-- name    : Formalism.L2.SG.Pf.BesselExpansion.frames_factor_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:37:32.993826+00:00
-- url     : https://prove2.me/theorems/7027a747-8cdf-5f0a-9d91-d146f44e2c54
-- title:
--   Bessel Expansion: frames factor le
-- statement:
--   The Bessel Expansion construction uses the frames factor le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/UniformTheoremBOfLocalFrame.lean#L62-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/UniformTheoremBOfLocalFrame.lean#L62-L94

import Definitions.hex_ed.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BesselExpansion
import Definitions.hex_09.hex_08.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceExpansion
import Definitions.hex_65.hex_96.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_UniformTheoremBOfLocalFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BesselExpansion
open MeasureTheory Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.BesselShellMomentBounds Formalism.MainNotions.RotatedPoints Formalism.MainNotions.S.Pv.Frames
variable (D : D7)
variable {D}

theorem Formalism.L2.SG.Pf.BesselExpansion.frames_factor_le {b ka Ch Cf : ℝ} {e r : ℕ} (hb : 1 ≤ b) (hka : 0 < ka) (hk1 : ka ≤ b ^ Ch)
    (hk2 : ka⁻¹ ≤ b ^ Ch) (hCh : 0 ≤ Ch) (hCf : 0 ≤ Cf) (he : 2 ≤ e) :
    max ka⁻¹ ka⁻¹⁻¹ ^ (Cf * ((2 * r + 2 : ℕ) : ℝ) ^ 2) * max (ka ^ r) (ka ^ r)⁻¹ ^ (Cf * ((2 * r + 2 : ℕ) : ℝ)) ≤
      b ^ (2 * Ch * Cf * ((2 * r + 2 : ℕ) : ℝ) ^ e) := by sorry
