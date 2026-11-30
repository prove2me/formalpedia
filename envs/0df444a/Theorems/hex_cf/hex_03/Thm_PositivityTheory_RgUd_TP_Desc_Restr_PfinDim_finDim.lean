-- Prove2me | Theorems.hex_cf.hex_03.Thm_PositivityTheory_RgUd_TP_Desc_Restr_PfinDim_finDim
-- name    : PositivityTheory.RgUd.TP.Desc.Restr.PfinDim.finDim
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:56:13.252133+00:00
-- url     : https://prove2.me/theorems/cf030a6e-dbef-5316-803c-8b6ef32a23e0
-- title:
--   Pfin Dim: fin Dim
-- statement:
--   The Pfin Dim construction uses the fin Dim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/FiniteDimensionalDescent/RestrictedCharpolys/PfinDim.lean#L11-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/FiniteDimensionalDescent/RestrictedCharpolys/PfinDim.lean#L11-L33

import Definitions.hex_0e.hex_7f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_RestrictedCharpolys_PullPieces
import Definitions.hex_02.hex_aa.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_RestrictedCharpolys_PfinDim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Restr PositivityTheory.RgUd.TP.Desc.Restr.PfinDim
open PositivityTheory.RgUd.TP.Desc.Restr

theorem PositivityTheory.RgUd.TP.Desc.Restr.PfinDim.finDim (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] :
    FinDim k := by sorry
