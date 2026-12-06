-- Prove2me | Theorems.hex_57.hex_73.Thm_Tile_Construction_Orientation_OrientationCertificate_race_case
-- name    : Tile.Construction.Orientation.OrientationCertificate.race_case
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-27T16:00:47.467936+00:00
-- url     : https://prove2.me/theorems/57731e81-a59c-4a27-882c-d430a9e80a50
-- title:
--   Lemma race_case (Orientation.OrientationCertificate)
-- statement:
--   Auxiliary lemma `Tile.Construction.Orientation.OrientationCertificate.race_case` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Orientation.OrientationCertificate`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/OrientationCertificate.lean#L361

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

theorem race_case (j s : Fin 4) (r : Tile.Construction.Race.Race55Source.Role)
    (hr : Tile.Construction.Orientation.RaceRet.Serial r)
    (hmem : Tile.Construction.Race.Labels.raceTile j s r ∈ starInventory.stock) :
    SumCase (.raceRet (.race j s r hr hmem)) := by sorry

end OrientationCertificate

end Orientation

end Construction

end Tile
