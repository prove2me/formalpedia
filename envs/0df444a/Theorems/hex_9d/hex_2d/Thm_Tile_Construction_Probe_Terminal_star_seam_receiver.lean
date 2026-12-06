-- Prove2me | Theorems.hex_9d.hex_2d.Thm_Tile_Construction_Probe_Terminal_star_seam_receiver
-- name    : Tile.Construction.Probe.Terminal.star_seam_receiver
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T13:46:15.087253+00:00
-- url     : https://prove2.me/theorems/9d2da8b3-58a6-515c-8ca6-cc96c2b7accc
-- title:
--   Lemma star_seam_receiver (Probe.Terminal)
-- statement:
--   Auxiliary lemma `Tile.Construction.Probe.Terminal.star_seam_receiver` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Probe.Terminal`). Source docstring: **The whole-U* receiver of the terminal port of a PROBE station is the apex head.** The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Probe/Terminal.lean#L409

import Definitions.hex_35.hex_de.Def_Tile_Construction_Probe_ReceiverEntryParents_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Probe.Terminal

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign (seamLabel outputDir)

open Tile.Construction.Probe.TailOwnPlatform (Inv inst Owner)

open Tile.Construction.FrameZero.ProbeTailOwnFibre (turn installed)

open Tile.Construction.FrameZero.ProbeTailOwnClass (P5Cls)

open Tile.Construction.Prefix.ProbeReader (Label labelSpell physicalSpell)

open Tile.Construction.Probe.StationFaces (TS)

open Tile.Construction.Probe.Receivers (stile)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

theorem star_seam_receiver (j : Fin 4) {a : PhysicalTile 3 Label} (ha : a ∈ TS) {q : Bool}
    (hq : a yp = some (.resetStart q .terminalKey)) {u : PhysicalTile 3 String}
    (hu : u ∈ starInventory.stock)
    (hD : u (outputDir j).opposite = some (seamLabel (j + 2) q)) :
    u = Tile.Construction.FrameZero.ApexSeamRepair.apexHead (j + 2) q := by sorry

end Terminal

end Probe

end Construction

end Tile
