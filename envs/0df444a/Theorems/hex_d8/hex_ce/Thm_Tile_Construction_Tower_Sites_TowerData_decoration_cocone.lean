-- Prove2me | Theorems.hex_d8.hex_ce.Thm_Tile_Construction_Tower_Sites_TowerData_decoration_cocone
-- name    : Tile.Construction.Tower.Sites.TowerData.decoration_cocone
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-27T16:54:35.404346+00:00
-- url     : https://prove2.me/theorems/d8ce76df-51b3-43c8-94ed-2b11c24202bc
-- title:
--   Lemma decoration_cocone (Tower.Embedding)
-- statement:
--   Auxiliary lemma `Tile.Construction.Tower.Sites.TowerData.decoration_cocone` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Tower.Embedding`). The formal statement is the source declaration verbatim. A definition of the construction uses this lemma, so it is published as a node and the definition imports it.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/Embedding.lean#L412

import Definitions.hex_b0.hex_1f.Def_Tile_Construction_Tower_Records_part2
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Tower.Sites

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Tower.RecordReindex Tile.Construction.Tower.RecipeReindex

open Tile.Construction.Tower.HseKeptMaterials

open Tile.Construction.Tower.LineageTransport SourceMaterial Classical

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

section Factor

variable {first middle last : (simulator code hcode hseed).State}
  {before : SourceHistory code hcode hseed first}
  {intermediate : SourceHistory code hcode hseed middle}
  {after : SourceHistory code hcode hseed last}
  {a : before.NonseedOccurrence} {b : intermediate.NonseedOccurrence}
  {c : after.NonseedOccurrence}

variable {rawA : RawSkeleton before} {rawB : RawSkeleton intermediate} {rawC : RawSkeleton after}
  {ancA : AuthenticatedAncestry rawA} {ancB : AuthenticatedAncestry rawB}
  {ancC : AuthenticatedAncestry rawC}

end Factor

namespace TowerData

variable (T : TowerData code hcode hseed)

theorem decoration_cocone (n : Nat) (o p : T.Occ n)
    (oldParent : ((T.cs n).raw.parent o).atom.ref = .birth (T.rk n p))
    (newParent : (T.rawL.parent (T.occL n o)).atom.ref = .birth (T.LH.rank (T.occL n p))) :
    CertificateTransport.Decoration (T.g n)
      ((T.cs n).ancestry.represented_parent o p oldParent)
      (T.ancL.represented_parent (T.occL n o) (T.occL n p) newParent) := by sorry

end TowerData

end

end Sites

end Tower

end Construction

end Tile
