-- Prove2me | Theorems.hex_8d.hex_5e.Thm_Tile_Construction_Prefix_PeriodicReturnContact_star_exit_recv
-- name    : Tile.Construction.Prefix.PeriodicReturnContact.star_exit_recv
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T06:53:21.582475+00:00
-- url     : https://prove2.me/theorems/8d5efe54-eb3d-558e-adca-249cc4dac1c0
-- title:
--   Lemma star_exit_recv (Prefix.PeriodicReturnContact)
-- statement:
--   Auxiliary lemma `Tile.Construction.Prefix.PeriodicReturnContact.star_exit_recv` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Prefix.PeriodicReturnContact`). Source docstring: Every U* receiver of the framed direct-return exit is the framed seal cap. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/PeriodicReturnContact.lean#L363

import Definitions.hex_c9.hex_01.Def_Tile_Construction_Family_ProbeTailChainPrivateClass
import Definitions.hex_9a.hex_8b.Def_Tile_Construction_Prefix_PeriodicReturnContact
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Tile.Construction.Prefix.PeriodicReturnContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Return

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Labels.SourceLabelGrammar (Closed)

open Tile.Construction.Family.ProbeTailChainPrivateClass (ChainCls)

open Tile.Construction.Odd.StationPrivateExclusion (QueryHead)

open Tile.Construction.Prefix.WorkingReset (returnExit)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  starInventory E N Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
  Tile.Construction.Passes.Delay.DepositRepairLabels.M
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem star_exit_recv (turn : Fin 4) (x : PhysicalTile 3 String)
    (hx : x ∈ starInventory.stock)
    (hf : x (turnJ turn xm).opposite = some (Tile.Construction.Frames.Frozen.label turn
        returnExit)) :
    x = Tile.Construction.Frames.Frozen.tile turn capTile := by sorry

end PeriodicReturnContact

end Prefix

end Construction

end Tile
