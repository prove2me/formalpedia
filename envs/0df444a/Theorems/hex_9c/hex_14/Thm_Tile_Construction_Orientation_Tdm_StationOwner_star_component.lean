-- Prove2me | Theorems.hex_9c.hex_14.Thm_Tile_Construction_Orientation_Tdm_StationOwner_star_component
-- name    : Tile.Construction.Orientation.Tdm.StationOwner.star_component
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:52:50.38795+00:00
-- url     : https://prove2.me/theorems/9c14410d-031e-5bd2-af21-5a643c387854
-- title:
--   Lemma star_component (Orientation.Tdm)
-- statement:
--   Auxiliary lemma `Tile.Construction.Orientation.Tdm.StationOwner.star_component` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Orientation.Tdm`). Source docstring: Exact native ownership of a directed station-port query in the entire installed stock. The source-face witness is consumed only for fresh-label exclusion and is supplied internally by each actual station or fork. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/Tdm.lean#L622

import Definitions.hex_26.hex_65.Def_Tile_Construction_Passes_Out_OutgoingSource
import Definitions.hex_8b.hex_43.Def_Tile_Construction_Travel_TrvRouteAdmitted_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Orientation.Tdm

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

namespace StationOwner

open Tile.Construction.Passes.Lift.Lift1J (LL Ent relabel inLab)

open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN)

open Tile.Construction.Passes.Tdm.LabelDir (spellGM setP)

open Tile.Construction.Passes.Tdm.StationRef (strTileM)

open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN)

open Tile.Construction.Passes.Tdm.SpellInj (castP)

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

theorem star_component (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (jm : Tile.Construction.Passes.Tdm.Core.Pass) (mu : Bool) (g : GLab) (hg : CanonN g = true)
        (f : Fin 4)
    (old : PhysicalTile 3 String)
        (hold : old ∈ Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock)
    (d : Direction 3) (oldFace : old d = some (Tile.Construction.Frames.Frozen.label f
        (spellGM jm mu g)))
    (face : t (Tile.Construction.Travel.TrvStationOrient.rot f
        (Tile.Construction.Passes.Tdn.StructJ.dirG g)) =
      some (Tile.Construction.Frames.Frozen.label f (spellGM jm mu g))) :
    ∃ j u, u ∈ Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock ∧ t =
        Tile.Construction.Frames.Frozen.tile j u := by sorry

end StationOwner

end Tdm

end Orientation

end Construction

end Tile
