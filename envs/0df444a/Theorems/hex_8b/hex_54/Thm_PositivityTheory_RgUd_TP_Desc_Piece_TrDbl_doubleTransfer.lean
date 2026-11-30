-- Prove2me | Theorems.hex_8b.hex_54.Thm_PositivityTheory_RgUd_TP_Desc_Piece_TrDbl_doubleTransfer
-- name    : PositivityTheory.RgUd.TP.Desc.Piece.TrDbl.doubleTransfer
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:51:14.968941+00:00
-- url     : https://prove2.me/theorems/8b542371-7fa0-5c36-b967-d7a51ce0a45b
-- title:
--   Tr Dbl: double Transfer
-- statement:
--   The Tr Dbl construction uses the double Transfer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/FiniteDimensionalDescent/ClosedOrbitPieces/DoubleTransfer.lean#L10-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/FiniteDimensionalDescent/ClosedOrbitPieces/DoubleTransfer.lean#L10-L19

import Definitions.hex_37.hex_94.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_DoubleTransferAlt
import Definitions.hex_7d.hex_92.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_FrobeniusReciprocity_SupportedInIffOfFrob
import Definitions.hex_24.hex_0e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_DoubleTransfer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory.PfBern.Frob PositivityTheory.RgUd.TP.Desc.Piece.Tr
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Piece PositivityTheory.RgUd.TP.Desc.Piece.TrDbl

theorem PositivityTheory.RgUd.TP.Desc.Piece.TrDbl.doubleTransfer : FrobeniusReciprocity → DoubleTransfer := by sorry
