-- Prove2me | Theorems.hex_70.hex_dc.Thm_Formalism_L2_SG_lowerTriangularModel_low_upper
-- name    : Formalism.L2.SG.lowerTriangularModel.low_upper
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T16:27:11.111564+00:00
-- url     : https://prove2.me/theorems/70dc1648-e9f9-5108-9837-61c6fb5e4ea5
-- title:
--   lower Triangular Model: low upper
-- statement:
--   The lower Triangular Model construction uses the low upper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/ModelSecond.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/ModelSecond.lean#L16-L19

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

theorem Formalism.L2.SG.lowerTriangularModel.low_upper (y : Formalism.FourierDecayAlt.C2.Lstidx w → ℂ) (i j : Fin m) (h : i < j) : L y i j = 0 := by sorry
