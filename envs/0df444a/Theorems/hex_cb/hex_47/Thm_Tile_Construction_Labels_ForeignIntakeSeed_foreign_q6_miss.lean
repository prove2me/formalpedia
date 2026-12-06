-- Prove2me | Theorems.hex_cb.hex_47.Thm_Tile_Construction_Labels_ForeignIntakeSeed_foreign_q6_miss
-- name    : Tile.Construction.Labels.ForeignIntakeSeed.foreign_q6_miss
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T15:23:05.388799+00:00
-- url     : https://prove2.me/theorems/cb470a4c-12c0-4230-93ad-d8cf5d4eda35
-- title:
--   Lemma foreign_q6_miss (Labels.ForeignIntakeSeed)
-- statement:
--   Auxiliary lemma `Tile.Construction.Labels.ForeignIntakeSeed.foreign_q6_miss` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Labels.ForeignIntakeSeed`). Source docstring: No actual foreign outgoing atom coincides with any Q6 script point. The actual receiver registration is retained throughout the seed/nonseed split. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Labels/ForeignIntakeSeed.lean#L67

import Definitions.hex_f0.hex_ac.Def_Tile_Construction_Passes_Cbp_Adm0
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Labels.ForeignIntakeSeed

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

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

theorem foreign_q6_miss
    {st : (simulator code hcode hseed).State}
    {placements : List (simulator code hcode hseed).Placement}
    {run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState
        placements st}
    {raw : RawSkeleton (SourceHistory.finite placements run)}
    (ancestry : AuthenticatedAncestry raw) (materials :
        SourceMaterial.AuthenticatedMaterials ancestry)
    (child : (SourceHistory.finite placements run).NonseedOccurrence)
    (c : ReceiverContext code) (role : ReceiverRole hcode hseed c)
    (hreg : (ancestry.registration child).source=.receiver c role)
    (o : (SourceHistory.finite placements run).NonseedOccurrence) (x : Occurrence)
    (hx : (ancestry.registration o).source=.outgoing x) (hne : x.owner≠c.receiver)
    (column : Fin c.original.bits.length) (index : Fin (c.q6Moves column).length)
    (hp : ((SourceHistory.finite placements run).placement o).position=
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c) (.q6 column index)).1) :
          False := by sorry

end

end ForeignIntakeSeed

end Labels

end Construction

end Tile
