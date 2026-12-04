-- Prove2me | Theorems.hex_49.hex_70.Thm_P2M_Formalism_L2_SG_Pf_AlTieLG_QuadAlg_span__06244e48a626
-- name    : P2M_Formalism_L2_SG_Pf_AlTieLG_QuadAlg_span__06244e48a626
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:18:51.406331+00:00
-- url     : https://prove2.me/theorems/4970d56f-8e2c-576a-a245-e59e84ae2351
-- title:
--   P2 M Formalism L2 SG Pf Al Tie LG Quad Alg span  06244e48a626: P2 M Formalism L2 SG Pf Al Tie LG Quad Alg span  06244e48a626
-- statement:
--   The P2 M Formalism L2 SG Pf Al Tie LG Quad Alg span  06244e48a626 construction uses the P2 M Formalism L2 SG Pf Al Tie LG Quad Alg span  06244e48a626 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/AlTieLG.lean#L82-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/AlTieLG.lean#L82-L84

import Mathlib
import Definitions.hex_61.hex_ee.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTieEta
import Definitions.hex_7b.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocUnram
import Definitions.hex_95.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTieLG
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] (T : A) (t n : K)
variable {T t n}

theorem P2M_Formalism_L2_SG_Pf_AlTieLG_QuadAlg_span__06244e48a626 (hQ : QuadAlg T t n) (z : A) : ∃ x y : K, z = algebraMap K A x + algebraMap K A y * T := by sorry

alias «Formalism».«L2».«SG».«Pf».«AlTieLG».«QuadAlg».«span'» := P2M_Formalism_L2_SG_Pf_AlTieLG_QuadAlg_span__06244e48a626
