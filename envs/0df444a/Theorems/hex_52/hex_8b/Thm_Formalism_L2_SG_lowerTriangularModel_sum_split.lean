-- Prove2me | Theorems.hex_52.hex_8b.Thm_Formalism_L2_SG_lowerTriangularModel_sum_split
-- name    : Formalism.L2.SG.lowerTriangularModel.sum_split
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T16:26:59.50615+00:00
-- url     : https://prove2.me/theorems/528b7a00-48b2-53c8-9d14-51e0b60bd546
-- title:
--   lower Triangular Model: sum split
-- statement:
--   The lower Triangular Model construction uses the sum split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/ModelSecond.lean#L42-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/ModelSecond.lean#L42-L50

import Definitions.hex_a1.hex_81.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ShearMp
import Definitions.hex_b3.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RootHaarLoc
import Definitions.hex_51.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ModelSecond
import Theorems.hex_76.hex_7d.Thm_Formalism_FourierDecayAlt_P_B2x5_sum_split

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.lowerTriangularModel
variable {m : ℕ} (w : Equiv.Perm (Fin m))
local notation "L" => Formalism.FourierDecayAlt.P.Dx2.Rad.low w

theorem Formalism.L2.SG.lowerTriangularModel.sum_split (y : Formalism.FourierDecayAlt.C2.Lstidx w → ℂ) (i j : Fin m) :
    ∑ c, L y i c * M w y c j = ∑ c ∈ Finset.univ.filter (fun c => j ≤ c ∧ c ≤ i), L y i c * M w y c j := by sorry
