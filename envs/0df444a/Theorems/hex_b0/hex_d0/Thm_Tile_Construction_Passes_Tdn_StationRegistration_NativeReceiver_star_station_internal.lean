-- Prove2me | Theorems.hex_b0.hex_d0.Thm_Tile_Construction_Passes_Tdn_StationRegistration_NativeReceiver_star_station_internal
-- name    : Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.star_station_internal
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T07:50:34.167607+00:00
-- url     : https://prove2.me/theorems/b0d02fb6-fc6a-4cdf-8642-66df2f242d22
-- title:
--   Lemma star_station_internal (Passes.Tdn.InternalStationReceiver)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.star_station_internal` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Tdn.InternalStationReceiver`). Source docstring: The same complete physical tile at an original internal TDN receiving face. All original parameters and source membership remain the exact public telescope. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Tdn/InternalStationReceiver.lean#L1499

import Definitions.hex_6f.hex_94.Def_Tile_Construction_Passes_Delay_DepositRepairStock
import Definitions.hex_33.hex_a0.Def_Tile_Construction_Passes_Cbp_RawCbp_grp
import Definitions.hex_8b.hex_43.Def_Tile_Construction_Travel_TrvRouteAdmitted_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (Ent LL inLab relabel)

open Tile.Construction.Passes.Tdn.StructJ (GLab tag spellG spellN entsN)

open Tile.Construction.Passes.Tdn.StationOrient (strTile)

open Tile.Construction.Probe.SpellFaithful3 (CanonN)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

namespace StationNamespace

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamRet

open Tile.Construction.Family.ProbeTailOwnForeign (drpStems q6dStems)

open Tile.Construction.Passes.Tdm.StationHeadGrammar (SepL)

namespace Z10B

end Z10B

end StationNamespace

namespace SourceAlphabet

end SourceAlphabet

namespace DelayFields

end DelayFields

theorem star_station_internal
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool)
    (en : Ent) (hen : en ∈ Tile.Construction.Passes.Tdn.StructJ.entsN p b)
    (internal : Tile.Construction.Passes.Tdn.StructJ.spellN j p b (inLab en) ≠
        Tile.Construction.Passes.Tdn.Core.lo j p 3)
    (f : Fin 4) (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (face : u (Tile.Construction.Travel.TrvStationOrient.rot f en.ind) =
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.StructJ.spellN j p
          b (inLab en)))) :
    u = Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdn.StationOrient.strTile j
        p b en) := by sorry

end NativeReceiver

end StationRegistration

end Tdn

end Passes

end Construction

end Tile
