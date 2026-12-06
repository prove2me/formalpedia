-- Prove2me | Theorems.hex_ba.hex_d3.Thm_Tile_Construction_Select_ReturnDispatchRegistration_select_return_dispatch_admitted
-- name    : Tile.Construction.Select.ReturnDispatchRegistration.select_return_dispatch_admitted
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:13:11.647453+00:00
-- url     : https://prove2.me/theorems/bad3e1d9-989d-55d3-a591-5d0eda5f4f2d
-- title:
--   Lemma select_return_dispatch_admitted (Select.ReturnDispatchRegistration)
-- statement:
--   Auxiliary lemma `Tile.Construction.Select.ReturnDispatchRegistration.select_return_dispatch_admitted` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Select.ReturnDispatchRegistration`). Source docstring: S2 admission from the original corrected-tower and terminal-return hypotheses. The actual child node is proved internally in this module. The root, its prior binding, and its first occurrence are constructed internally and kept in the same existential package throughout. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/ReturnDispatchRegistration.lean#L540

import Definitions.hex_15.hex_6b.Def_Tile_Construction_Select_SeamLifts
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Select.TerminalReturnGeometry

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Checker.FiniteSingletonTrace (PhysicalMove PhysicalTile)

open Tile.Construction.Family.SelectKeyedRoute (Key Port Role sourceFaces spell launchSpell zm zp)

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef NativeFrame StringMove)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit)

open Tile.Construction.Prefix.Source (SelectReturnRole AuthSource)

end Tile.Construction.Select.TerminalReturnGeometry

set_option autoImplicit false

namespace Tile.Construction.Select.ReturnDispatchRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Family.SelectKeyedRoute (zm zp launchSpell)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef)

open Tile.Construction.Select.TerminalReturnGeometry

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end

end Tile.Construction.Select.ReturnDispatchRegistration

set_option autoImplicit false

namespace Tile.Construction.Select.ReturnDispatchRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Select.SeamReification (cbpHeader)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

theorem select_return_dispatch_admitted
    (raw : RawSkeleton history) (n : ℕ) (T : Tower raw n)
    (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (before : SelectReturnRole) (oldChoice : EntryRef)
    (hprev : (Tile.Construction.Tower.BirthStep.prevOf T c hc p hp).source =
      .selectReturn before oldChoice)
    (body : before.extra = false)
    (terminal : before.index.val + 1 = before.moves.length) :
    Tile.Construction.Select.SeamLifts.Admitted raw c (Tile.Construction.Tower.BirthStep.prevOf T c
        hc) := by sorry

end

end ReturnDispatchRegistration

end Select

end Construction

end Tile
