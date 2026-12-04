-- Prove2me | Theorems.hex_bd.hex_cf.Thm_Formalism_L2_SG_Pf_ZsVolGrp_inv_eq_adj
-- name    : Formalism.L2.SG.Pf.ZsVolGrp.inv_eq_adj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T20:40:32.929115+00:00
-- url     : https://prove2.me/theorems/bdcfe482-6533-5a20-9dd7-c35d88a5ca20
-- title:
--   Zs Vol Grp: inv eq adj
-- statement:
--   The Zs Vol Grp construction uses the inv eq adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ZsVolGrp.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ZsVolGrp.lean#L25-L26

import Definitions.hex_09.hex_5e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ZsVolCut
import Definitions.hex_34.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntLowMul
import Definitions.hex_d5.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ZsVolGrp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ZsVolGrp
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.Pf.ZsVolCut Matrix
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {R : Type*} [CommRing R] {n : ℕ}

theorem Formalism.L2.SG.Pf.ZsVolGrp.inv_eq_adj {l : Matrix (Fin n) (Fin n) R} (h : l.det = 1) : l⁻¹ = l.adjugate := by sorry
