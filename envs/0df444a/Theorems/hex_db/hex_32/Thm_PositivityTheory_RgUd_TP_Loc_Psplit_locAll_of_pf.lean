-- Prove2me | Theorems.hex_db.hex_32.Thm_PositivityTheory_RgUd_TP_Loc_Psplit_locAll_of_pf
-- name    : PositivityTheory.RgUd.TP.Loc.Psplit.locAll_of_pf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:51:05.291364+00:00
-- url     : https://prove2.me/theorems/db32b7c3-ffd8-56a9-9e49-31bc07ffbb45
-- title:
--   Psplit: loc All of pf
-- statement:
--   The Psplit construction uses the loc All of pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/LocalTraceForms/Psplit.lean#L25-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/LocalTraceForms/Psplit.lean#L25-L32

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

theorem PositivityTheory.RgUd.TP.Loc.Psplit.locAll_of_pf : PositivityTheory.RgUd.TP.Loc.Split k → PositivityTheory.RgUd.TP.Loc.LocChi k → LocAll k := by sorry
