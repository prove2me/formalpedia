-- Prove2me | Theorems.hex_88.hex_3f.Thm_Formalism_L2_SG_Pf_AlTieLG_val_int
-- name    : Formalism.L2.SG.Pf.AlTieLG.val_int
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T16:09:45.163642+00:00
-- url     : https://prove2.me/theorems/883ffa5d-fadf-568e-9471-962c4d3edaee
-- title:
--   Al Tie LG: val int
-- statement:
--   The Al Tie LG construction uses the val int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/AlTieLG.lean#L317-L318
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/AlTieLG.lean#L317-L318

import Mathlib
import Definitions.hex_61.hex_ee.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTieEta
import Definitions.hex_7b.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocUnram
import Definitions.hex_95.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTieLG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AlTieLG
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.AlTie
  Formalism.L2.SG.Pf.AlTieEta Filter Topology
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

theorem Formalism.L2.SG.Pf.AlTieLG.val_int (x : 𝓞 F) : Valued.v (iotaR v x) = v.intValuation x := by sorry
