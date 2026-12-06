-- Prove2me | Theorems.hex_86.hex_76.Thm_Tile_Construction_Return_EntryRecipeCover_entryRecipeCover
-- name    : Tile.Construction.Return.EntryRecipeCover.entryRecipeCover
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:56:41.851157+00:00
-- url     : https://prove2.me/theorems/86765381-0280-56fa-9f3a-528cfd0ea6a1
-- title:
--   Lemma entryRecipeCover (Return.EntryRecipeCover)
-- statement:
--   Auxiliary lemma `Tile.Construction.Return.EntryRecipeCover.entryRecipeCover` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Return.EntryRecipeCover`). Source docstring: **EntryRecipeCover**, unconditionally. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Return/EntryRecipeCover.lean#L38

import Definitions.hex_91.hex_1e.Def_Tile_Construction_Passes_Cbp_MaterialStep_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Return.EntryRecipeCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

theorem entryRecipeCover (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Tile.Construction.Passes.Cbp.MaterialStep.EntryRecipeCover code
        hcode hseed := by sorry

end EntryRecipeCover

end Return

end Construction

end Tile
