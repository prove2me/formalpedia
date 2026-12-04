-- Prove2me | Theorems.hex_74.hex_aa.Thm_Formalism_L2_SG_Pf_AlTieLG_unit_of_noRoot
-- name    : Formalism.L2.SG.Pf.AlTieLG.unit_of_noRoot
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:00:19.168206+00:00
-- url     : https://prove2.me/theorems/74aa7905-7edc-5d25-962f-cc549a6fc942
-- title:
--   Al Tie LG: unit of no Root
-- statement:
--   The Al Tie LG construction uses the unit of no Root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/AlTieLG.lean#L159-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/AlTieLG.lean#L159-L188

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
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] (T : A) (t n : K)
variable {T t n}

theorem Formalism.L2.SG.Pf.AlTieLG.unit_of_noRoot (hQ : QuadAlg T t n) (h : ¬ ∃ β : K, β ^ 2 - t * β + n = 0) :
    ∀ z : A, z ≠ 0 → IsUnit z := by sorry
