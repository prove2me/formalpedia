-- Prove2me | Theorems.hex_c9.hex_08.Thm_Tile_Construction_Orientation_OrientationCertificate_selectStation_case
-- name    : Tile.Construction.Orientation.OrientationCertificate.selectStation_case
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-27T16:00:20.416547+00:00
-- url     : https://prove2.me/theorems/c908ad60-9dd8-4493-b7a8-75b4fac8c0af
-- title:
--   Lemma selectStation_case (Orientation.OrientationCertificate)
-- statement:
--   Auxiliary lemma `Tile.Construction.Orientation.OrientationCertificate.selectStation_case` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Orientation.OrientationCertificate`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/OrientationCertificate.lean#L417

import Definitions.hex_7f.hex_3e.Def_Tile_Construction_Orientation_OrientationCertificate
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Orientation.OrientationCertificate

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock ordinaryHead)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem selectStation_case (k : Fin 4)
    (o : Tile.Construction.Orientation.SelectOccurrence.EvenOccurrence k) :
    SumCase (.gateSelect (.station k o)) := by sorry

end OrientationCertificate

end Orientation

end Construction

end Tile
