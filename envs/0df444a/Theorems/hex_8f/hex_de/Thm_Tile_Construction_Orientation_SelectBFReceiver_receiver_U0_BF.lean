-- Prove2me | Theorems.hex_8f.hex_de.Thm_Tile_Construction_Orientation_SelectBFReceiver_receiver_U0_BF
-- name    : Tile.Construction.Orientation.SelectBFReceiver.receiver_U0_BF
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:02:35.020033+00:00
-- url     : https://prove2.me/theorems/8fde3995-5313-5ae2-b584-fd8022bfc81b
-- title:
--   Lemma receiver_U0_BF (Orientation.SelectBFReceiver)
-- statement:
--   Auxiliary lemma `Tile.Construction.Orientation.SelectBFReceiver.receiver_U0_BF` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Orientation.SelectBFReceiver`). Source docstring: Actual old-inventory provenance uses only the concrete BF namespace. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/SelectBFReceiver.lean#L35

import Definitions.hex_41.hex_8a.Def_Tile_Construction_Orientation_Projection_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectBFReceiver

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select (Label PTile)

open Tile.Construction.Family.SelectSpelling (spell)

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Labels.SelExhaustion (σk σk_symm DigitBF)

open Tile.Construction.Orientation.SelectKeyedFibre (renderKeyed)

open Tile.Construction.Orientation.SelectKeyedClassifier (Receiver queryLabel)

open Tile.Construction.Family.SelectKeyedRoute (Key Port Index)

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Select.Select.Data.stock Tile.Construction.Select.Select.Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N

theorem receiver_U0_BF (k : Fin 4) (parity : Bool) (key : Key) (p : Port)
    (hLd : DigitBF k (queryLabel k parity key p)) (e : Direction 3) (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.Labels.Inventory.r5Inventory.stock)
    (hul : u (σk k e).opposite = some (queryLabel k parity key p)) :
    Receiver k parity key p e u := by sorry

end SelectBFReceiver

end Orientation

end Construction

end Tile
