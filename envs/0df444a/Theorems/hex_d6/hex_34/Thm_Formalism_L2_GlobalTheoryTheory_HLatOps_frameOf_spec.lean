-- Prove2me | Theorems.hex_d6.hex_34.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_frameOf_spec
-- name    : Formalism.L2.GlobalTheoryTheory.HLatOps.frameOf_spec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:36:11.500406+00:00
-- url     : https://prove2.me/theorems/d6346a88-5d9e-42f5-b17f-e97ea5d919cb
-- title:
--   HLat Ops: frame Of spec
-- statement:
--   The HLat Ops construction uses the frame Of spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/HLatOpsP.lean#L360-L368
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/HLatOpsP.lean#L360-L368

import Definitions.hex_55.hex_df.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOps
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_db.hex_35.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ExistsNsmulMem
import Definitions.hex_28.hex_fe.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_TruncatedLatticeHolds
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.HLatOps
open Formalism.BasicNotions Formalism.HN Formalism.HermitianLatticesTheory

theorem Formalism.L2.GlobalTheoryTheory.HLatOps.frameOf_spec {ι : Type} [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℂ} (hG : G.PosDef) :
    IsUnit (frameOf G).det ∧ ((frameOf G)⁻¹).conjTranspose * (frameOf G)⁻¹ = G := by sorry
