-- Prove2me | Theorems.hex_ca.hex_99.Thm_Tile_Construction_Passes_Out_BtermLiftRegistration_star_bterm_receiver
-- name    : Tile.Construction.Passes.Out.BtermLiftRegistration.star_bterm_receiver
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:39:57.992962+00:00
-- url     : https://prove2.me/theorems/ca999efb-a6ba-52f7-b66e-6d2cf8c69042
-- title:
--   Lemma star_bterm_receiver (Passes.Out.BtermLiftRegistration)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Out.BtermLiftRegistration.star_bterm_receiver` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Out.BtermLiftRegistration`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Out/BtermLiftRegistration.lean#L1313

import Definitions.hex_61.hex_ba.Def_Tile_Construction_Passes_Delay_DepositRepairContacts_grp
import Definitions.hex_25.hex_ea.Def_Tile_Construction_Tower_PredSeams_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

open Tile.Checker.FiniteSingletonTrace in
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
  Tile.Construction.Platform.Construction.codeData

attribute [local irreducible] Tile.Construction.Passes.Lift.Lift1J.stockG

namespace Tile.Construction.Passes.Out.BtermLiftOwnership

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet

open Tile.Construction.Family.ProbeTailOwnForeign (drpStems q6dStems)

open Tile.Construction.Passes.Delay.DepositRepairStock

namespace BtermZ10B

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

end BtermZ10B

end Tile.Construction.Passes.Out.BtermLiftOwnership

namespace Tile.Construction.Passes.Out.BtermLiftContact

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (GLab LL Ent ents tag tag' relabel spellG spellC recvTile readerTileL)

open Tile.Construction.Passes.Lift.Lft1Control (initial)

open Tile.Construction.Passes.Lift.Lft1Spelling (northPortSpell)

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lft1StationOrient (strTile)

open Tile.Construction.Passes.Lift.LftCopyGrammar (unpaint StationFace RecvCopy RouteFace)

end Tile.Construction.Passes.Out.BtermLiftContact

namespace Tile.Construction.Passes.Out.BtermLiftCbp

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.Select (Label)

end Tile.Construction.Passes.Out.BtermLiftCbp

namespace Tile.Construction.Passes.Out.BtermLiftF

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Family.F0TaggedCore (FGlue render)

open Tile.Construction.Passes.Out.BtermLiftContact (initialLabel initialLU)

end Tile.Construction.Passes.Out.BtermLiftF

namespace Tile.Construction.Passes.Out.BtermLiftRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos zm zp)

open Tile.Construction.Tower.History

open Tile.Construction.Passes.Out.OutgoingSource (Occurrence SourcePiece WordVersion OutExit NativeFrame EntryRef plainTile Engine)

open Tile.Construction.Family.SelectKeyedRoute (sourceFaces spell)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end

end Tile.Construction.Passes.Out.BtermLiftRegistration

namespace Tile.Construction.Passes.Out.BtermLiftRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (zm)

open Tile.Construction.Tower.History

open Tile.Construction.Passes.Out.OutgoingSource (Occurrence SourcePiece WordVersion OutExit plainTile)

theorem star_bterm_receiver (side : Fin 4) (odd : Bool)
    (tile : PhysicalTile 3 String)
    (stock : tile ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (face : tile zm = some (Tile.Construction.Frames.Frozen.label
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
      (Tile.Construction.Family.SelectKeyedRoute.launchSpell side odd .bterm))) :
    tile = plainTile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
      (Tile.Construction.Passes.Lift.Lft1Reader.readerTile
        (Tile.Construction.Passes.Delay.Control.Parity.ofBool (!odd))
        Tile.Construction.Passes.Lift.Lft1Control.initial false .lu) := by sorry

end BtermLiftRegistration

end Out

end Passes

end Construction

end Tile
