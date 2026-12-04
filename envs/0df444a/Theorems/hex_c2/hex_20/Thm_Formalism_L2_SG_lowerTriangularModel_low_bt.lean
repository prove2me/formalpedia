-- Prove2me | Theorems.hex_c2.hex_20.Thm_Formalism_L2_SG_lowerTriangularModel_low_bt
-- name    : Formalism.L2.SG.lowerTriangularModel.low_bt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T16:26:58.111801+00:00
-- url     : https://prove2.me/theorems/c22049af-31b7-5f2f-be58-f382648064df
-- title:
--   lower Triangular Model: low bt
-- statement:
--   The lower Triangular Model construction uses the low bt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/ModelSecond.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/ModelSecond.lean#L24-L26

import Definitions.hex_a1.hex_81.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ShearMp
import Definitions.hex_b3.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RootHaarLoc
import Definitions.hex_51.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ModelSecond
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

theorem Formalism.L2.SG.lowerTriangularModel.low_bt (y : Formalism.FourierDecayAlt.C2.Lstidx w → ℂ) : (L y).BlockTriangular OrderDual.toDual := by sorry
