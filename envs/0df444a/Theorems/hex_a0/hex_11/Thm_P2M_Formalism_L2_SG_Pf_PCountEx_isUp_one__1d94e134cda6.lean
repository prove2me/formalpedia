-- Prove2me | Theorems.hex_a0.hex_11.Thm_P2M_Formalism_L2_SG_Pf_PCountEx_isUp_one__1d94e134cda6
-- name    : P2M_Formalism_L2_SG_Pf_PCountEx_isUp_one__1d94e134cda6
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T13:37:10.306647+00:00
-- url     : https://prove2.me/theorems/a011a00d-fb0d-58ef-82c2-36cc065fbc5e
-- title:
--   P2 M Formalism L2 SG Pf PCount Ex is Up one  1d94e134cda6: P2 M Formalism L2 SG Pf PCount Ex is Up one  1d94e134cda6
-- statement:
--   The P2 M Formalism L2 SG Pf PCount Ex is Up one  1d94e134cda6 construction uses the P2 M Formalism L2 SG Pf PCount Ex is Up one  1d94e134cda6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/TargetFact.lean#L45-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/TargetFact.lean#L45-L46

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

theorem P2M_Formalism_L2_SG_Pf_PCountEx_isUp_one__1d94e134cda6 {K : Type*} [CommRing K] {n : ℕ} : IsUp (1 : Matrix (Fin n) (Fin n) K) := by sorry

alias «Formalism».«L2».«SG».«Pf».«PCountEx».«isUp_one'» := P2M_Formalism_L2_SG_Pf_PCountEx_isUp_one__1d94e134cda6
