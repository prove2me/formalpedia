-- Prove2me | Theorems.hex_91.hex_35.Thm_Formalism_L2_SG_Pf_AlTieLG_not_prime_of_root
-- name    : Formalism.L2.SG.Pf.AlTieLG.not_prime_of_root
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T19:56:09.628162+00:00
-- url     : https://prove2.me/theorems/9135ea02-97c3-511b-9ec9-aa5b7fe4609d
-- title:
--   Al Tie LG: not prime of root
-- statement:
--   The Al Tie LG construction uses the not prime of root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/AlTieLG.lean#L420-L468
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/AlTieLG.lean#L420-L468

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
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (p : PlF D) {θ : D.host.E} {c tr nm : 𝓞 D.host.F}
variable {p}

theorem Formalism.L2.SG.Pf.AlTieLG.not_prime_of_root (h : ThetaAt p θ c tr nm) (β : p.adicCompletion D.host.F)
    (hβ : β ^ 2 - iotaR p tr * β + iotaR p nm = 0) :
    ¬ (p.asIdeal.map (algebraMap (𝓞 D.host.F) (𝓞 D.host.E))).IsPrime := by sorry
