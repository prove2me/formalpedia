-- Prove2me | Theorems.hex_55.hex_5b.Thm_Tile_Construction_Passes_Tdn_StationRegistration_NativeReceiver_StationNamespace_Z10B_installed
-- name    : Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.StationNamespace.Z10B.installed
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:29:40.01584+00:00
-- url     : https://prove2.me/theorems/555b02d5-0638-4ccf-b34c-fd9d0aaa17a2
-- title:
--   Lemma installed (Passes.Tdn.InternalStationReceiver)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.StationNamespace.Z10B.installed` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Tdn.InternalStationReceiver`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Tdn/InternalStationReceiver.lean#L458

import Definitions.hex_27.hex_c4.Def_Tile_Construction_Passes_Tdn_RouteRegistration_grp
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

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

open Tile.Construction.Family.ProbeTailOwnForeign (drpStems q6dStems)

open Tile.Construction.Passes.Tdm.StationHeadGrammar (SepL)

namespace Z10B

theorem installed (j : Fin 4) : Free Ns (Tile.Construction.Labels.Inventory.r5Inventory.family
    (Tile.Construction.Labels.Inventory.Fam.z10b j)) := by sorry

end Z10B

end StationNamespace

end NativeReceiver

end StationRegistration

end Tdn

end Passes

end Construction

end Tile
