-- Prove2me | Theorems.hex_9b.hex_3d.Thm_Tile_Construction_Orientation_Lft_Dead_nonF_ne
-- name    : Tile.Construction.Orientation.Lft.Dead.nonF_ne
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:01:09.918028+00:00
-- url     : https://prove2.me/theorems/9b3d5e24-3c3b-5df5-ace6-12547677d9ae
-- title:
--   Lemma nonF_ne (Orientation.Lft)
-- statement:
--   Auxiliary lemma `Tile.Construction.Orientation.Lft.Dead.nonF_ne` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Orientation.Lft`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/Lft.lean#L1403

import Definitions.hex_41.hex_8a.Def_Tile_Construction_Orientation_Projection_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Orientation.Lft

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock)

open Tile.Construction.Family.FOrientCore (OrientedBy)

open Tile.Construction.Passes.Lift.LftCopyGrammar (RecvLft)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

open Tile.Construction.Passes.Lift.Lift1J (Ent ents relabel inLab tag spellG spellG2)

open Tile.Construction.Passes.Lift.CopyFamily (Pass Mode identityState)

open Tile.Construction.Passes.Lift.LftCopyGrammar (copyStationTile copyRouteTile)

namespace Boundary

end Boundary

namespace Dead

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

theorem nonF_ne (fam : Tile.Construction.Labels.Inventory.Fam)
    (nonF : ∀ k, fam ≠ .f k)
    (u : PhysicalTile 3 String)
    (hu : u ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family fam).stock)
    (e : Direction 3) (p : Parity) (q : State)
    (hdead : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey q = none) (f : Fin 4) :
    u e ≠ some (query f p q) := by sorry

end Dead

end Lft

end Orientation

end Construction

end Tile
