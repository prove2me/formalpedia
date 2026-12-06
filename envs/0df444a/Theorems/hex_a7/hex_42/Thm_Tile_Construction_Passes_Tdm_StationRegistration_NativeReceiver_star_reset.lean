-- Prove2me | Theorems.hex_a7.hex_42.Thm_Tile_Construction_Passes_Tdm_StationRegistration_NativeReceiver_star_reset
-- name    : Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.star_reset
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T08:21:36.051551+00:00
-- url     : https://prove2.me/theorems/a7426ceb-5cdb-5b7b-aaf6-8fd0ddedf9a5
-- title:
--   Lemma star_reset (Passes.Tdm.StationRegistration)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.star_reset` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Tdm.StationRegistration`). Source docstring: The final fork uses its actual full source tile and its original yp face to exclude repair-fresh labels before recovering the real route head. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Tdm/StationRegistration.lean#L1261

import Definitions.hex_6f.hex_94.Def_Tile_Construction_Passes_Delay_DepositRepairStock
import Definitions.hex_33.hex_a0.Def_Tile_Construction_Passes_Cbp_RawCbp_grp
import Definitions.hex_8b.hex_43.Def_Tile_Construction_Travel_TrvRouteAdmitted_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.StationRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

namespace StationNamespace

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamRet

open Tile.Construction.Family.ProbeTailOwnForeign (drpStems q6dStems)

open Tile.Construction.Passes.Tdm.StationHeadGrammar (SepL StemInL)

namespace Z10B

end Z10B

end StationNamespace

namespace NativeReceiver

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

open Tile.Construction.Passes.Lift.Lift1J (LL Ent relabel inLab)

open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN)

open Tile.Construction.Passes.Tdm.LabelDir (spellGM setP)

open Tile.Construction.Passes.Tdm.StationRef (strTileM)

open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN)

open Tile.Construction.Passes.Tdm.SpellInj (castP)

open Tile.Construction.Passes.Tdn.RouteJ (EntR eT eLo eW eH allE inLabR roleTileL luE)

open Tile.Construction.Probe.SpellFaithful3 (tagsN codeG Shp)

open Tile.Construction.Passes.Delay.SpellFaithful2 (codeT)

theorem star_reset (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool) (f : Fin 4)
    (face : t (Tile.Construction.Travel.TrvStationOrient.rot f ym) =
      some (Tile.Construction.Frames.Frozen.label f (spellGM jm mu (.rdr 0 p .reset)))) :
    t = Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdm.RouteRef.rTileM jm mu p
        (Tile.Construction.Passes.Tdn.RouteJ.headE eT)) := by sorry

end NativeReceiver

end StationRegistration

end Tdm

end Passes

end Construction

end Tile
