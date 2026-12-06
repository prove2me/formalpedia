-- Prove2me | Theorems.hex_a8.hex_28.Thm_Tile_Construction_Prefix_PeriodicReturnContact_star_return_recv
-- name    : Tile.Construction.Prefix.PeriodicReturnContact.star_return_recv
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T06:53:20.349404+00:00
-- url     : https://prove2.me/theorems/a8286f38-1841-55cf-a37c-ac440ab3321c
-- title:
--   Lemma star_return_recv (Prefix.PeriodicReturnContact)
-- statement:
--   Auxiliary lemma `Tile.Construction.Prefix.PeriodicReturnContact.star_return_recv` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Prefix.PeriodicReturnContact`). Source docstring: Every U* receiver of a framed internal periodic-return output is the frame image of a periodic-return source receiver on the opposite face. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/PeriodicReturnContact.lean#L335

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

theorem star_return_recv (turn : Fin 4) (r : Role) (d : Direction 3) (p : Port)
    (hp : Internal p) (hface : typedFaces r d = some p) (x : PhysicalTile 3 String)
    (hx : x ∈ starInventory.stock)
    (hf : x (turnJ turn d).opposite = some (Tile.Construction.Frames.Frozen.label turn (spell p))) :
    ∃ u ∈ family.fibre d.opposite (some (spell p)), x =
        Tile.Construction.Frames.Frozen.tile turn u := by sorry

end PeriodicReturnContact

end Prefix

end Construction

end Tile
