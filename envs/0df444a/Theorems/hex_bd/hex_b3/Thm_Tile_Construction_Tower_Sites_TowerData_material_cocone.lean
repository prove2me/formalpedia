-- Prove2me | Theorems.hex_bd.hex_b3.Thm_Tile_Construction_Tower_Sites_TowerData_material_cocone
-- name    : Tile.Construction.Tower.Sites.TowerData.material_cocone
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-27T17:01:27.912507+00:00
-- url     : https://prove2.me/theorems/bdb31a07-5f18-4af1-953e-d401076cd785
-- title:
--   Lemma material_cocone (Tower.Embedding)
-- statement:
--   Auxiliary lemma `Tile.Construction.Tower.Sites.TowerData.material_cocone` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Tower.Embedding`). Source docstring: Every stage's actual material reaches the limit's chosen snapshot material. The formal statement is the source declaration verbatim. A definition of the construction uses this lemma, so it is published as a node and the definition imports it.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/Embedding.lean#L585

import Definitions.hex_74.hex_e6.Def_Tile_Construction_Tower_Materials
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

theorem material_cocone (n : Nat) (o : T.Occ n) (target : Stage code)
    (ht : stage (T.reg n o) = some target) :
    ∃ (targetL : Stage code)
      (htL : stage (T.ancL.registration (T.occL n o)).source = some targetL),
      CertificateTransport.Material (T.g n) (T.occL n)
        ((T.cs n).materials.material o target ht)
        (T.materialsL.material (T.occL n o) targetL htL) := by sorry

end TowerData

end

end Sites

end Tower

end Construction

end Tile
