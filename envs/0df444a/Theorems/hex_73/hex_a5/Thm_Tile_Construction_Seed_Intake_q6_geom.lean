-- Prove2me | Theorems.hex_73.hex_a5.Thm_Tile_Construction_Seed_Intake_q6_geom
-- name    : Tile.Construction.Seed.Intake.q6_geom
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T10:30:39.810807+00:00
-- url     : https://prove2.me/theorems/73a5f5e1-8ae8-57a5-bf81-9bddc2340f93
-- title:
--   Lemma q6_geom (Seed.Intake)
-- statement:
--   Auxiliary lemma `Tile.Construction.Seed.Intake.q6_geom` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Seed.Intake`). Source docstring: A typed odd Q6 station piece cell lies on the generated geometry of its bit. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Seed/Intake.lean#L206

import Definitions.hex_df.hex_da.Def_Tile_Construction_Prefix_Source
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Seed.Intake

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Model.ServiceInstallLayout (opp rotSide gX gY incoming sideStep)

open Tile.Construction.Chain.RetentionCommit (InCube at_ dirOf)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Seed.LaneVacant (ResCell)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem q6_geom {d0 d1 mark : Bool} {cc : List (Bool × Bool)}
    {fs : List (Bool × List (Bool × Bool))}
        {body : List Tile.Construction.Prefix.ReaderTriggerWord.BodySymbol}
    {ds : List Bool} (word : List Bool)
    (hword : word = Tile.Construction.Prefix.ReaderTriggerWord.deliveredWord d0 d1 mark cc fs body
        ds)
    (hfs : fs.length = 14) (j : ℕ) (hj : j < word.length)
    {m : Position 3 × TileType 3 (GluePort String)}
    (hm : m ∈ q6SourcePiece true (q6StateBefore word j) (word.get ⟨j,hj⟩)) :
    ∃ S : Tile.Construction.Prefix.Q6serGen.QState, m.1 ∈
        Tile.Construction.Prefix.Q6serGen.qgeom (Tile.Construction.Prefix.Q6serGen.qgeoOf S
        (word.get ⟨j,hj⟩)) := by sorry

end

end Intake

end Seed

end Construction

end Tile
