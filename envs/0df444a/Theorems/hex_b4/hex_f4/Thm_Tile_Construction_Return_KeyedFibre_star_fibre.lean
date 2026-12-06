-- Prove2me | Theorems.hex_b4.hex_f4.Thm_Tile_Construction_Return_KeyedFibre_star_fibre
-- name    : Tile.Construction.Return.KeyedFibre.star_fibre
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T05:00:12.500923+00:00
-- url     : https://prove2.me/theorems/b4f4fd6b-7052-4c6a-87e1-4d23463f63d5
-- title:
--   Lemma star_fibre (Return.KeyedFibre)
-- statement:
--   Auxiliary lemma `Tile.Construction.Return.KeyedFibre.star_fibre` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Return.KeyedFibre`). Source docstring: **The whole-U\* fibre** of a framed keyed non-launch label. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Return/KeyedFibre.lean#L588

import Definitions.hex_6f.hex_94.Def_Tile_Construction_Passes_Delay_DepositRepairStock
import Definitions.hex_0b.hex_5d.Def_Tile_Construction_Return_KeyedReturnContact_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Return.KeyedFibre

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.SelectKeyedRoute (Port Key Role spell launchSpell stem keyName parityName phaseName)

section Station

open Tile.Construction.Family.SelectSpelling (nativeSpell? evenTemplates oddTemplates keyNames stationNames evenPrivate oddPrivate)

open Tile.Construction.Select.Select

end Station

section Fibre

open Tile.Construction.Select.Select

open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

theorem star_fibre (side : Fin 4) (p : Bool) (κ : Key) (π : Port) (hπ : π ≠ .launch)
    (t : PhysicalTile 3 String)
        (ht : t ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (e : Direction 3) (he : t e = some (keyedLabel side p κ π)) :
    Concl side p κ π t ((σ side).symm e) := by sorry

end Fibre

end KeyedFibre

end Return

end Construction

end Tile
