-- Prove2me | Theorems.hex_8e.hex_8f.Thm_LateralTheory_E_SimplicialPieceDiscrete_Piece_of
-- name    : LateralTheory.E.SimplicialPieceDiscrete.Piece_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T16:04:08.222155+00:00
-- url     : https://prove2.me/theorems/8e8f2732-71a3-5a7e-b9ec-4ba169415a29
-- title:
--   Simplicial Piece Discrete: Piece of
-- statement:
--   The Simplicial Piece Discrete construction uses the Piece of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SimplicialPieceDiscrete.lean#L72-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SimplicialPieceDiscrete.lean#L72-L72

import Definitions.hex_90.hex_47.Def_Development_EtaleCohomology_EtaleSheaves_SimplicialPieceRelations
import Definitions.hex_04.hex_28.Def_Development_EtaleCohomology_EtaleSheaves_SimplicialPieceDiscrete
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.SimplicialPieceRelations SimplicialObject SimplicialObject.Augmented
open LateralTheory LateralTheory.E LateralTheory.E.SimplicialPieceDiscrete
variable (R : Type) [CommRing R]
variable {R}

theorem LateralTheory.E.SimplicialPieceDiscrete.Piece_of : LateralTheory.E.TruncationPieces.Piece := by sorry
