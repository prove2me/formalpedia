-- Prove2me | Theorems.hex_87.hex_67.Thm_Tile_Construction_Chain_ProbeRegistration_zero_contact_last
-- name    : Tile.Construction.Chain.ProbeRegistration.zero_contact_last
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:27:28.213814+00:00
-- url     : https://prove2.me/theorems/87674953-739e-53b5-b977-40ecc877569e
-- title:
--   Lemma zero_contact_last (Chain.ProbeRegistration)
-- statement:
--   Auxiliary lemma `Tile.Construction.Chain.ProbeRegistration.zero_contact_last` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Chain.ProbeRegistration`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Chain/ProbeRegistration.lean#L280

import Definitions.hex_22.hex_99.Def_Tile_Construction_Chain_TemplatesAll_part2_grp
import Init.Data.String.Lemmas.Pattern.TakeDrop.String
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Chain.ProbeRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Chain.ProbeTailRouteChain (Ann walkA walkMovesT exitT exitA chainBlockers)

open Tile.Construction.Prefix.ProbeTailRouteChainReceiver (Node nodeTile nodeInF nodeInW recv chainExitStock exitTileT)

open Tile.Construction.Prefix.ProbeTailRouteChainWire (W spellW launchS)

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Chain.Render (zmD zpD)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

section NewTiles

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositPrefixForeign

end NewTiles

theorem zero_contact_last (n m i : ℕ) (hi : i + 1 = (walkA n m).length)
    (r : Tile.Construction.Passes.Lift.ChainStock.Role)
        (hr : ((walkA n m)[i]'(by omega)).node = .role r)
    (d : Direction 3) (w : W) (hprod : Tile.Construction.Passes.Lift.ChainStock.faces r d =
        some (spellW w))
    (q : Node) (hq : recv w = some q) (hqw : nodeInW q = w) (hqf : nodeInF q = d.opposite) :
    (nbr ((walkA n m)[i]'(by omega)).pos d ∈ chainBlockers n m ∨
      nbr ((walkA n m)[i]'(by omega)).pos d ∈ ((walkA n m).take i).map Ann.pos) ∨
    (nbr ((walkA n m)[i]'(by omega)).pos d = (exitA n m).pos ∧ nodeTile q = exitTileT) := by sorry

end

end ProbeRegistration

end Chain

end Construction

end Tile
