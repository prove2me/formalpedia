-- Prove2me | Theorems.hex_bd.hex_68.Thm_Tile_Construction_Orientation_SelectFibre_slot_star_fibre
-- name    : Tile.Construction.Orientation.SelectFibre.slot_star_fibre
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:18:23.232803+00:00
-- url     : https://prove2.me/theorems/bd68aaca-11eb-516d-8fb9-43cf513f0541
-- title:
--   Lemma slot_star_fibre (Orientation.SelectFibre)
-- statement:
--   Auxiliary lemma `Tile.Construction.Orientation.SelectFibre.slot_star_fibre` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Orientation.SelectFibre`). Source docstring: Exact whole-U* receiving fibre for every actual even station slot face other than the initial LU input. No Checked or closure premise is supplied. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/SelectFibre.lean#L125

import Definitions.hex_06.hex_77.Def_Tile_Construction_Select_ShapeFacts_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectFibre

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Passes.Choice

open Tile.Construction.Native.SelectClassifier Tile.Construction.Labels.SelExhaustion

open Tile.Construction.Select.CertNative

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N

theorem slot_star_fibre (k : Fin 4) (s : Fin (tab k).base.data.n)
    (b a : Bool) (j : ℕ) (x : Slot)
    (hx : ((tab k).base.data.slots b ((tab k).base.data.pick s b a).1)[j]? = some x)
    (e : Direction 3) (l : Label)
    (hface : (tab k).base.data.tile x.2.1 ((tab k).base.data.rowOf s b a) e = some l)
    (hentry : ¬ (j = 0 ∧ e = zm)) :
    starInventory.fibre (σk k e).opposite (some (Tile.Construction.Select.Fibres.rlab k l)) =
      (incomingTiles (srcSys (tab k))
        ((tab k).base.data.tile x.2.1 ((tab k).base.data.rowOf s b a)) e).image
        (renderSelect k false) := by sorry

end SelectFibre

end Orientation

end Construction

end Tile
