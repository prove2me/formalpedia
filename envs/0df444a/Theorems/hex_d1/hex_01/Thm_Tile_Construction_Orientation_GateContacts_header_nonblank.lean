-- Prove2me | Theorems.hex_d1.hex_01.Thm_Tile_Construction_Orientation_GateContacts_header_nonblank
-- name    : Tile.Construction.Orientation.GateContacts.header_nonblank
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:56:17.387102+00:00
-- url     : https://prove2.me/theorems/d10153f9-927a-5ca2-ac88-1d0ca7cbf572
-- title:
--   Lemma header_nonblank (Orientation.GateContacts)
-- statement:
--   Auxiliary lemma `Tile.Construction.Orientation.GateContacts.header_nonblank` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Orientation.GateContacts`). The formal statement is the source declaration verbatim. A definition of the construction uses this lemma, so it is published as a node and the definition imports it.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/GateContacts.lean#L222

import Definitions.hex_41.hex_8a.Def_Tile_Construction_Orientation_Projection_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Orientation.GateContacts

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.Construction.Orientation.Projection

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Platform.Construction.simulator

theorem header_nonblank (turn : Fin 4) :
    Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.nonblank (header turn) = true := by sorry

end GateContacts

end Orientation

end Construction

end Tile
