-- Prove2me | Theorems.hex_c8.hex_48.Thm_Tile_Construction_Orientation_Oddsel_Transport_slot_length
-- name    : Tile.Construction.Orientation.Oddsel.Transport.slot_length
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:02:07.811315+00:00
-- url     : https://prove2.me/theorems/c848b6a7-1715-5bd5-a1d3-457fd1b0ffb0
-- title:
--   Lemma slot_length (Orientation.Oddsel)
-- statement:
--   Auxiliary lemma `Tile.Construction.Orientation.Oddsel.Transport.slot_length` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Orientation.Oddsel`). The formal statement is the source declaration verbatim. A definition of the construction uses this lemma, so it is published as a node and the definition imports it.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/Oddsel.lean#L74

import Definitions.hex_41.hex_8a.Def_Tile_Construction_Orientation_Projection_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Orientation.Oddsel

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select

open Tile.Construction.Select.Select.Data (occList)

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Labels.SelExhaustion (σk)

open Tile.Construction.Orientation.SelectOccurrence (Occurrence)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Select.Select.Data.stock Tile.Construction.Select.Select.Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N

noncomputable section

namespace Transport

open Tile.Construction.Passes.Cbp.StationLinks

theorem slot_length (k : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData k).rows) :
    ((Tile.Construction.Family.Select.oddData k).elbow.slots r.b r.bp).length =
      ((Tile.Construction.Family.Select.oddData k).slots r.b r.bp).length := by sorry

end Transport

end

end Oddsel

end Orientation

end Construction

end Tile
