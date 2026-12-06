-- Prove2me | Theorems.hex_58.hex_0b.Thm_Tile_Construction_Passes_Fan_Links_fan_serial
-- name    : Tile.Construction.Passes.Fan.Links.fan_serial
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T18:38:51.190538+00:00
-- url     : https://prove2.me/theorems/580bd04f-c13f-58ec-ae67-da6c7cbce11d
-- title:
--   Lemma fan_serial (Passes.Fan.Links)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Fan.Links.fan_serial` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Fan.Links`). Source docstring: **Item E**: the FAN trunk through any gate is one serial chain. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/Links.lean#L918

import Definitions.hex_27.hex_c4.Def_Tile_Construction_Passes_Tdn_RouteRegistration_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Links

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Checker.FiniteSingletonTrace (PhysicalTile PhysicalMove RouteOK LocalStepOK SingletonRow translateMove indexedIncoming)

open Tile.Construction.Passes.Fan.Core (Label Parity Bay State)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove stationOrigin)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece fanTile fupTile)

open Tile.Construction.Passes.Fup.Links (Ch PathTo Seam placed phi rawAt RLink)

end Tile.Construction.Passes.Fan.Links

namespace Tile.Construction.Passes.Fan.Links.HeaderLabel

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Checker.FiniteSingletonTrace (PhysicalTile PhysicalMove RouteOK LocalStepOK SingletonRow translateMove indexedIncoming)

open Tile.Construction.Passes.Fan.Core (Label Parity Bay State)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove stationOrigin)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece fanTile fupTile)

open Tile.Construction.Passes.Fup.Links (Ch PathTo Seam placed phi rawAt RLink)

open Tile.Construction.Passes.Fan.Spelling

open Tile.Construction.Labels.StringReplaceCertificate

open _root_.String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

end Tile.Construction.Passes.Fan.Links.HeaderLabel

namespace Tile.Construction.Passes.Fan.Links

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Checker.FiniteSingletonTrace (PhysicalTile PhysicalMove RouteOK LocalStepOK SingletonRow translateMove indexedIncoming)

open Tile.Construction.Passes.Fan.Core (Label Parity Bay State)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove stationOrigin)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece fanTile fupTile)

open Tile.Construction.Passes.Fup.Links (Ch PathTo Seam placed phi rawAt RLink)

section Root

variable (root : Root)

attribute [local irreducible] FCh

theorem fan_serial (live : root.fanFinalState = .done) (bay : Bay) :
    Serial (fanTrunk root live bay) := by sorry

end Root

end Links

end Fan

end Passes

end Construction

end Tile
