-- Prove2me | Theorems.hex_77.hex_5e.Thm_Formalism_L2_SG_Pf_StabIntLat_bt_mem
-- name    : Formalism.L2.SG.Pf.StabIntLat.bt_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T07:20:34.319563+00:00
-- url     : https://prove2.me/theorems/775eec2f-58b7-543d-b6ac-cd63e87bdc76
-- title:
--   Stab Int Lat: bt mem
-- statement:
--   The Stab Int Lat construction uses the bt mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SgmPinvEq.lean#L77-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SgmPinvEq.lean#L77-L83

import Mathlib
import Definitions.hex_a5.hex_f9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_UnitCons
import Definitions.hex_8f.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SgmPinvEq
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.PairVal Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.PtCell Formalism.L2.SG.RealObj
  Formalism.L2.SG.Pf.BlockPermutation Formalism.L2.SG.Pf.StabIntSh
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabIntLat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (w : Point D.host.E (D.R.rS + 1))

theorem Formalism.L2.SG.Pf.StabIntLat.bt_mem {X : MatR D} (hG : GrD X) (a c : Fin (D.R.rS + 1)) (hac : a < c) :
    bt D X a c ∈ ddPow D (c.val - a.val) := by sorry
