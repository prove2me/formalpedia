-- Prove2me | Theorems.hex_97.hex_b4.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_span_L
-- name    : Formalism.L2.GlobalTheoryTheory.HLatOps.Iso.span_L
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T03:35:11.121465+00:00
-- url     : https://prove2.me/theorems/97b42a54-1cb7-4027-9d15-38476afb4a20
-- title:
--   Iso: span L
-- statement:
--   The Iso construction uses the span L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/HLatOpsP.lean#L241-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/HLatOpsP.lean#L241-L244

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
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {A B : HLat K}

theorem Formalism.L2.GlobalTheoryTheory.HLatOps.Iso.span_L (I : Iso A B) : Submodule.span K (B.L : Set B.V) =
    (Submodule.span K (A.L : Set A.V)).map I.e.toLinearMap := by sorry
