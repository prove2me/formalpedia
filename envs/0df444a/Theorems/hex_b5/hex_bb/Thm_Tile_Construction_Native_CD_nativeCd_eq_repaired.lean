-- Prove2me | Theorems.hex_b5.hex_bb.Thm_Tile_Construction_Native_CD_nativeCd_eq_repaired
-- name    : Tile.Construction.Native.CD.nativeCd_eq_repaired
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T10:12:22.23164+00:00
-- url     : https://prove2.me/theorems/b5bb7e3f-156d-5fab-9880-e4faccdc3d8a
-- title:
--   Lemma nativeCd_eq_repaired (Native.CD)
-- statement:
--   Auxiliary lemma `Tile.Construction.Native.CD.nativeCd_eq_repaired` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Native.CD`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Native/CD.lean#L189

import Definitions.hex_db.hex_eb.Def_Tile_Construction_Native_ExecutableCompiler_part2_grp
import Definitions.hex_87.hex_08.Def_Tile_Construction_Return_CdInstalledRepair
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Native.CD

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.CDprime (xm sourceFaces)

open Tile.Construction.Return.Generated (inventoryTileAt startT)

open Tile.Construction.Return.CdNativeJ (konnTile)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

theorem nativeCd_eq_repaired (s : Fin 4) :
    Tile.Construction.Native.BoardS.nativeCd s =
      Tile.Construction.Return.CdInstalledRepair.fCS' s
          (Tile.Construction.Return.CdCoherence.spellCD 2 s) := by sorry

end

end CD

end Native

end Construction

end Tile
