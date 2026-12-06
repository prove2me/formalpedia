-- Prove2me | Theorems.hex_80.hex_d1.Thm_Tile_Construction_Prefix_ChainRegistration_raw_q6_chain_admitted
-- name    : Tile.Construction.Prefix.ChainRegistration.raw_q6_chain_admitted
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:22:29.967195+00:00
-- url     : https://prove2.me/theorems/80d19350-5dd3-5b34-8a6c-fa84b8b51b5e
-- title:
--   Lemma raw_q6_chain_admitted (Prefix.ChainRegistration)
-- statement:
--   Auxiliary lemma `Tile.Construction.Prefix.ChainRegistration.raw_q6_chain_admitted` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Prefix.ChainRegistration`). Source docstring: Actual final-column terminal-fork branch of SourceRegistration. The same HEAD bound and raw parent are consumed by the existing checked assembly. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/ChainRegistration.lean#L389

import Definitions.hex_15.hex_6b.Def_Tile_Construction_Select_SeamLifts
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6ChainHeadRepair

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Prefix.Q6ChainHeadRepair

set_option autoImplicit false

namespace Tile.Construction.Prefix.ChainRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos yp zp)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Prefix.StationRoute Tile.Construction.Prefix.StationContact

open Tile.Construction.Prefix.Q6ChainHeadRepair

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Passes.Out.OutgoingSource (stationOrigin)

open Tile.Construction.Family.OwnedFrame (turnJ)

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

variable {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

theorem raw_q6_chain_admitted (raw : RawSkeleton history) {n : Nat}
    (T : Tower raw n) (child : history.NonseedOccurrence)
    (atRank : history.rank child = n)
    (parent : history.NonseedOccurrence) (earlier : history.rank parent < history.rank child)
    (parentRef : (raw.parent child).atom.ref = .birth (history.rank parent))
    (context : ReceiverContext code) (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length)
    (source : (prevOf T child atRank parent earlier).source = .receiver context (.q6 column index))
    (terminal : index.val + 1 = (context.q6Moves column).length)
    (lastColumn : column.val + 1 = context.original.bits.length) :
    Tile.Construction.Select.SeamLifts.Admitted raw child (prevOf T child atRank) := by sorry

end

end ChainRegistration

end Prefix

end Construction

end Tile
