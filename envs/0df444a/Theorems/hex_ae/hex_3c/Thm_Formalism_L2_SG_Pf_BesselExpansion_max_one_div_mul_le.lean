-- Prove2me | Theorems.hex_ae.hex_3c.Thm_Formalism_L2_SG_Pf_BesselExpansion_max_one_div_mul_le
-- name    : Formalism.L2.SG.Pf.BesselExpansion.max_one_div_mul_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:32:52.004815+00:00
-- url     : https://prove2.me/theorems/ae3cd746-dc62-5c71-b947-731047652b62
-- title:
--   Bessel Expansion: max one div mul le
-- statement:
--   The Bessel Expansion construction uses the max one div mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BesselExpansion.lean#L57-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BesselExpansion.lean#L57-L63

import Definitions.hex_06.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_WeightedUniformRotatedOfExpansion
import Definitions.hex_b8.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_TheoremBConstants
import Definitions.hex_ed.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BesselExpansion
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

theorem Formalism.L2.SG.Pf.BesselExpansion.max_one_div_mul_le (α g : ℝ) (hα : 0 < α) (hg : 0 < g) :
    max 1 (1 / (α * g)) ≤ max 1 α⁻¹ * max 1 (1 / g) := by sorry
