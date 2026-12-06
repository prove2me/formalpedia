-- Prove2me | Theorems.hex_86.hex_0e.Thm_Tile_Construction_Return_KeyedReturnContact_body_contact
-- name    : Tile.Construction.Return.KeyedReturnContact.body_contact
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:11:49.841795+00:00
-- url     : https://prove2.me/theorems/860e2140-daf8-48ba-acbd-308d9f147ee0
-- title:
--   Lemma body_contact (Return.KeyedReturnContact)
-- statement:
--   Auxiliary lemma `Tile.Construction.Return.KeyedReturnContact.body_contact` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Return.KeyedReturnContact`). Source docstring: **Whole-U* contact of a placed keyed-return body cell** (any frame of the CBP turn). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Return/KeyedReturnContact.lean#L143

import Definitions.hex_6f.hex_94.Def_Tile_Construction_Passes_Delay_DepositRepairStock
import Definitions.hex_0b.hex_5d.Def_Tile_Construction_Return_KeyedReturnContact_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Return.KeyedReturnContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute (Port Key Role sourceFaces spell)

open Tile.Construction.Passes.Out.BtermLiftJ (RT tileOf refSys refStock bodyM routeM blockers luTile standTile inDir recvR)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame)

open Tile.Construction.Family.OwnedFrame (turnJ)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

theorem body_contact (side : Fin 4) (odd : Bool) (key : Key) (f : NativeFrame)
    (hf : f.turn = Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) (m i : ℕ)
        (hi : i + 1 < (bodyM m).length)
    (x : PhysicalTile 3 String)
        (hx : x ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (d : Direction 3)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (placeMove side odd key f ((bodyM m)[i]'(by omega))).2 x d) :
    (nbr (placeMove side odd key f ((bodyM m)[i]'(by omega))).1 d =
        (placeMove side odd key f ((bodyM m)[i + 1]'hi)).1 ∧
      x = (placeMove side odd key f ((bodyM m)[i + 1]'hi)).2) ∨
    (∃ q ∈ blockers m, nbr (placeMove side odd key f ((bodyM m)[i]'(by omega))).1 d = f.place q) ∨
    (∃ q ∈ ((bodyM m).take i).map Prod.fst,
      nbr (placeMove side odd key f ((bodyM m)[i]'(by omega))).1 d = f.place q) := by sorry

end KeyedReturnContact

end Return

end Construction

end Tile
