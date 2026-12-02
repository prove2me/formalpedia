-- Prove2me | Theorems.hex_c7.hex_02.Thm_LateralTheory_E_SimplicialPieceRelations_piece_of
-- name    : LateralTheory.E.SimplicialPieceRelations.piece_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T15:55:55.618746+00:00
-- url     : https://prove2.me/theorems/c702c070-5dc9-5d5c-93bb-6407bbd8bca8
-- title:
--   Simplicial Piece Relations: piece of
-- statement:
--   The Simplicial Piece Relations construction uses the piece of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SimplicialPieceRelations.lean#L70-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SimplicialPieceRelations.lean#L70-L92

import Definitions.hex_45.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_FiltPf
import Definitions.hex_90.hex_47.Def_Development_EtaleCohomology_EtaleSheaves_SimplicialPieceRelations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.TruncationPieces LateralTheory.E.FiltPf
open LateralTheory LateralTheory.E LateralTheory.E.SimplicialPieceRelations
variable {R : Type} [CommRing R]

theorem LateralTheory.E.SimplicialPieceRelations.piece_of (hD : Disc0) : Piece := by sorry
