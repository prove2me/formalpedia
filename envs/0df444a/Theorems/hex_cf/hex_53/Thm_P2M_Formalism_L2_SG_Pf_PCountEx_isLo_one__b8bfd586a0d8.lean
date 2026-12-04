-- Prove2me | Theorems.hex_cf.hex_53.Thm_P2M_Formalism_L2_SG_Pf_PCountEx_isLo_one__b8bfd586a0d8
-- name    : P2M_Formalism_L2_SG_Pf_PCountEx_isLo_one__b8bfd586a0d8
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T13:38:31.805927+00:00
-- url     : https://prove2.me/theorems/cf539226-cc10-565d-bd5d-a65fac184d01
-- title:
--   P2 M Formalism L2 SG Pf PCount Ex is Lo one  b8bfd586a0d8: P2 M Formalism L2 SG Pf PCount Ex is Lo one  b8bfd586a0d8
-- statement:
--   The P2 M Formalism L2 SG Pf PCount Ex is Lo one  b8bfd586a0d8 construction uses the P2 M Formalism L2 SG Pf PCount Ex is Lo one  b8bfd586a0d8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/TargetFact.lean#L42-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/TargetFact.lean#L42-L43

import Mathlib
import Definitions.hex_a2.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocRealAtOrd
import Definitions.hex_ec.hex_0a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountLoc
import Definitions.hex_3c.hex_69.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PcIntGen
import Definitions.hex_01.hex_e2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TargetFact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField IsDedekindDomain ValuativeRel Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.LsDatumB
  Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.PCountEx
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K : Type*} [CommRing K] {n : ℕ}

theorem P2M_Formalism_L2_SG_Pf_PCountEx_isLo_one__b8bfd586a0d8 {K : Type*} [CommRing K] {n : ℕ} : IsLo (1 : Matrix (Fin n) (Fin n) K) := by sorry

alias «Formalism».«L2».«SG».«Pf».«PCountEx».«isLo_one'» := P2M_Formalism_L2_SG_Pf_PCountEx_isLo_one__b8bfd586a0d8
