-- Prove2me | Theorems.hex_6b.hex_1a.Thm_PositivityTheory_RgUd_TP_Loc_Psplit_locOff_of_pf
-- name    : PositivityTheory.RgUd.TP.Loc.Psplit.locOff_of_pf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:51:08.095012+00:00
-- url     : https://prove2.me/theorems/6b1aa200-d98e-5a2d-9ddd-95f57f61f872
-- title:
--   Psplit: loc Off of pf
-- statement:
--   The Psplit construction uses the loc Off of pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/LocalTraceForms/Psplit.lean#L34-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/LocalTraceForms/Psplit.lean#L34-L45

import Definitions.hex_a6.hex_a3.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_LocalTraceForms_ExistsClopenSep
import Definitions.hex_15.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_LocalTraceForms_ContinuousCp
import Definitions.hex_18.hex_4f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_LocalTraceForms_Psplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial GroundTheory.Automorphic.Whittaker Set
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Loc PositivityTheory.RgUd.TP.Loc.Psplit
open PositivityTheory.RgUd.T PositivityTheory.RgUd.TP
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.RgUd.TP.Loc.Psplit.locOff_of_pf : PositivityTheory.RgUd.TP.Loc.Split k → PositivityTheory.RgUd.TP.Loc.LocChi k → LocOff k := by sorry
