-- Prove2me | Theorems.hex_9c.hex_78.Thm_GlobalTheory_Mem_JIota_heq_iota_iff_eq_trans_castAdelicGroup
-- name    : GlobalTheory.Mem.JIota.heq_iota_iff_eq_trans_castAdelicGroup
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T04:10:14.000862+00:00
-- url     : https://prove2.me/theorems/9c78aae8-6a3f-5b78-9f2f-bde216c69dbe
-- title:
--   JIota: heq iota iff eq trans cast Adelic Group
-- statement:
--   The JIota construction uses the heq iota iff eq trans cast Adelic Group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeqIotaIffEqTransCastAdelicGroup.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeqIotaIffEqTransCastAdelicGroup.lean#L15-L23

import Mathlib
import Definitions.hex_b6.hex_26.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodPartHasComplexCoordinates
import Definitions.hex_21.hex_65.Def_Formalism_LocalToGlobal_IndefiniteReal_SpOfRwRange
import Definitions.hex_4f.hex_9f.Def_Formalism_LocalToGlobal_IndefiniteReal_EvalTieTOne
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_c7.hex_a8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowsJoinPinned
import Definitions.hex_a3.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowLevelMatch
import Definitions.hex_28.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeqIotaIffEqTransCastAdelicGroup
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.IndefR.Lev Formalism.L2.Theta NumberField MeasureTheory GlobalTheory.Mem.SJ Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.RowDict Formalism.L2.SG.ColDict
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.JIota

theorem GlobalTheory.Mem.JIota.heq_iota_iff_eq_trans_castAdelicGroup (D : D7) (I : Formalism.MainNotions.S.AutInst) (h : I = Formalism.L2.SG.InstExistsPf.instOf D)
    (ι : GA D (D.sp.Y 0) ≃* I.GA) :
    HEq ι (Formalism.IndefR.RationalEmbedding.iota D).toMulEquiv ↔
      ι = ((Formalism.IndefR.RationalEmbedding.iota D).trans (Formalism.L2.SG.RowsJoinPinned.castGA h.symm)).toMulEquiv := by sorry
