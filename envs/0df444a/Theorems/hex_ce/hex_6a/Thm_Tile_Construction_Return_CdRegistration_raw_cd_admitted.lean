-- Prove2me | Theorems.hex_ce.hex_6a.Thm_Tile_Construction_Return_CdRegistration_raw_cd_admitted
-- name    : Tile.Construction.Return.CdRegistration.raw_cd_admitted
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:12:50.935471+00:00
-- url     : https://prove2.me/theorems/ce6adc45-a857-5a15-8d97-561a93487c91
-- title:
--   Lemma raw_cd_admitted (Return.CdRegistration)
-- statement:
--   Auxiliary lemma `Tile.Construction.Return.CdRegistration.raw_cd_admitted` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Return.CdRegistration`). Source docstring: **Non-terminal CD parent.** A birth whose registered raw parent is a non-terminal CD role of a receiver context is admitted (as the next CD move). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Return/CdRegistration.lean#L270

import Definitions.hex_a2.hex_a1.Def_Tile_Construction_Race_Spell_grp
import Definitions.hex_15.hex_6b.Def_Tile_Construction_Select_SeamLifts
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Return.CdRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Return.RetNativeJ (rotD)

open Tile.Construction.Race.Labels (OutHead)

open Tile.Construction.Return.RetLabels (RetNs)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

theorem raw_cd_admitted (raw : RawSkeleton history) {n : Nat} (T : Tower raw n)
    (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (r : ReceiverContext code) (i : Fin (r.cdMoves hcode hseed).length)
    (hnext : i.val + 1 < (r.cdMoves hcode hseed).length)
    (hs : (prevOf T c hc p hp).source = .receiver r (.cd i)) :
    Admitted raw c (prevOf T c hc) := by sorry

end

end CdRegistration

end Return

end Construction

end Tile
