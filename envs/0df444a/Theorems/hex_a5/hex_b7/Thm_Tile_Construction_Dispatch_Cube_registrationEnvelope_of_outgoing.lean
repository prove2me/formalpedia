-- Prove2me | Theorems.hex_a5.hex_b7.Thm_Tile_Construction_Dispatch_Cube_registrationEnvelope_of_outgoing
-- name    : Tile.Construction.Dispatch.Cube.registrationEnvelope_of_outgoing
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T18:08:43.133399+00:00
-- url     : https://prove2.me/theorems/a5b7db8e-1f7e-5475-92ab-054554188940
-- title:
--   Lemma registrationEnvelope_of_outgoing (Dispatch.Cube)
-- statement:
--   Auxiliary lemma `Tile.Construction.Dispatch.Cube.registrationEnvelope_of_outgoing` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Dispatch.Cube`). Source docstring: **`RegistrationEnvelope` from the outgoing half alone.** The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Dispatch/Cube.lean#L665

import Definitions.hex_bf.hex_b0.Def_Tile_Construction_Dispatch_Anchor
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Dispatch.Cube

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece)

open Tile.Construction.Dispatch.Anchor (AnchoredRoot)

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render recsFrom recSyms segsOf segSyms flagSyms cbSyms preSyms postSyms Sym)

open Tile.Construction.Select.SiteIndex (bits bits_cons bits_append)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

section Lengths

end Lengths

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section CBP

variable {root : Root} (h : AnchoredRoot code hcode hseed root)
  (phase : Fin (root.content.n+1))

include h

end CBP

section FUP

variable {root : Root} (h : AnchoredRoot code hcode hseed root) (pass : Fin 9)

include h

end FUP

open Tile.Checker.FiniteSingletonTrace (PhysicalMove)

open Tile.Construction.Passes.Fan.Route (segmentPiece lowerCorners lowerPoints routeColumn point tailPoints tailPiece serialPiece headPoints)

section FAN

variable {root : Root} (h : AnchoredRoot code hcode hseed root)

include h

end FAN

theorem registrationEnvelope_of_outgoing
    (out : Tile.Construction.Dispatch.Anchor.OutgoingFromDispatch code hcode hseed)
    (roots : Tile.Construction.Dispatch.Anchor.RootsCanonical code hcode hseed) :
    Tile.Construction.Invariant.RootOwnership.RegistrationEnvelope code hcode hseed := by sorry

end Cube

end Dispatch

end Construction

end Tile

end
