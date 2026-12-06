-- Prove2me | Theorems.hex_d7.hex_37.Thm_Tile_Construction_Passes_Tdm_ShearBoundaryConsistent_travel_tdn_bits_local_ne
-- name    : Tile.Construction.Passes.Tdm.ShearBoundaryConsistent.travel_tdn_bits_local_ne
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:23:58.815491+00:00
-- url     : https://prove2.me/theorems/d7375672-28b2-553d-be78-719a32a24a69
-- title:
--   Lemma travel_tdn_bits_local_ne (Passes.Tdm.ShearBoundaryConsistent)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Tdm.ShearBoundaryConsistent.travel_tdn_bits_local_ne` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Tdm.ShearBoundaryConsistent`). Source docstring: Full original TRAVEL to original TDN source comparison. The actual next bit list suffices; no identification of WordVersion metadata occurs. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Tdm/ShearBoundaryConsistent.lean#L288

import Definitions.hex_f4.hex_47.Def_Tile_Construction_Travel_SourceRegistrationTotal_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.ShearBoundaryConsistent

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Lift.Lift1J (Pt Ent)

open Tile.Construction.Passes.Out.BtermLiftJ (P sh tailC segC headPiece headCell)

open Tile.Construction.Travel.AdjacentConsistent (trvCells)

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece WordVersion Engine StringMove)

open Tile.Construction.Passes.Lift.Lift1J (Parity)

open Tile.Construction.Chain.LiftOutBox (sx)

open Tile.Construction.Travel.AdjacentConsistent (up17)

theorem travel_tdn_bits_local_ne (w w' : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (j : Tile.Construction.Passes.Tdn.Core.Pass)
        (turn : Fin 4)
    (hL : 2 ≤ w.bits.length) (hbits : w'.bits=Engine.output (.travel mode) w.bits)
    (a b : StringMove)
    (ha : a ∈ (Tile.Construction.Arm.Passes.travelPieces w p mode).flatMap (fun P => P.moves turn))
    (hb : b ∈ (Tile.Construction.Arm.Passes.passPieces ⟨w',.tdn j p.flip.toBool⟩).flatMap
      (fun P => P.moves turn)) : a.1 ≠ Tile.Checker.TreeStock.pos 0 17 0 + b.1 := by sorry

end ShearBoundaryConsistent

end Tdm

end Passes

end Construction

end Tile
