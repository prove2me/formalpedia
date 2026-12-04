-- Prove2me | Theorems.hex_cf.hex_46.Thm_Formalism_L2_SG_Pf_FibQ_cq_mul_right
-- name    : Formalism.L2.SG.Pf.FibQ.cq_mul_right
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:36:44.656042+00:00
-- url     : https://prove2.me/theorems/cf46c74d-07f5-5541-8dab-de6ecbc57242
-- title:
--   Fib Q: cq mul right
-- statement:
--   The Fib Q construction uses the cq mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/IntMTranspose.lean#L37-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/IntMTranspose.lean#L37-L43

import Mathlib
import Definitions.hex_63.hex_04.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MemROf
import Definitions.hex_2f.hex_45.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IntMTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix
open ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FibQ
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups PI.PairValDefs PI.NRCW IsDedekindDomain
  Formalism.L2.SG.TermLoc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (Z : LocDat D) (p : PlF D) (g : Formalism.MainNotions.S.Loc.SplitG (Z.M p).L)

theorem Formalism.L2.SG.Pf.FibQ.cq_mul_right {X B : Formalism.L2.SG.LsDatumB.MatP D p} (hX : Cq Z p g X) (hB : IntM Z p B) : Cq Z p g (X * B) := by sorry
