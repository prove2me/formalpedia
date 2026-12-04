-- Prove2me | Theorems.hex_5b.hex_2c.Thm_Formalism_L2_SG_Pf_BesselExpansion_gap_transfer
-- name    : Formalism.L2.SG.Pf.BesselExpansion.gap_transfer
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:33:58.959862+00:00
-- url     : https://prove2.me/theorems/5b2c057e-c8e0-5867-bfa7-14c663f1a802
-- title:
--   Bessel Expansion: gap transfer
-- statement:
--   The Bessel Expansion construction uses the gap transfer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/UniformTheoremBOfLocalFrame.lean#L29-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/UniformTheoremBOfLocalFrame.lean#L29-L38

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

theorem Formalism.L2.SG.Pf.BesselExpansion.gap_transfer {n : ℕ} {ε : Fin n → Bool} {lam lam' : Fin n → ℝ} {h d : ℝ} (hg : GapAtLeast ε lam h)
    (hd : ∀ s, |lam' s - lam s| ≤ d) : GapAtLeast ε lam' (h - 2 * d) := by sorry
