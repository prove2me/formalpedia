-- Prove2me | Theorems.hex_96.hex_5d.Thm_Tile_Construction_Reset_EntryCover_reset_point
-- name    : Tile.Construction.Reset.EntryCover.reset_point
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T16:59:51.397728+00:00
-- url     : https://prove2.me/theorems/965d0900-2a21-5c84-b67f-38a9d2fc7e4c
-- title:
--   Lemma reset_point (Reset.EntryCover)
-- statement:
--   Auxiliary lemma `Tile.Construction.Reset.EntryCover.reset_point` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Reset.EntryCover`). Source docstring: Every RESET-row site is written by an actual PROBE role of the same row, an actual RESET role of the preceding row, or (row `0`, head stop) an actual Q6 role. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Reset/EntryCover.lean#L120

import Definitions.hex_eb.hex_a1.Def_Tile_Construction_Tower_PositiveParent_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Reset.EntryCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Tower.EntryAncestry (RBefore rPhase)

open Tile.Checker.TreeStock (pos)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem reset_point (ctx : ReceiverContext code) (row : Fin ctx.height) (q : Position 3)
    (hq : q ∈ resetSites ctx row) :
    (∃ i : Fin (ctx.probeMoves hcode hseed ⟨row.val, by have := row.isLt; omega⟩).length,
      ((ctx.probeMoves hcode hseed ⟨row.val, by have := row.isLt; omega⟩).get i).1 = q) ∨
    (∃ (k : Nat) (hk : row.val = k + 1)
      (i : Fin (ctx.resetMoves hcode hseed ⟨k, by have := row.isLt; omega⟩).length),
      ((ctx.resetMoves hcode hseed ⟨k, by have := row.isLt; omega⟩).get i).1 = q) ∨
    (row.val = 0 ∧ ∃ (col : Fin ctx.original.bits.length) (i : Fin (ctx.q6Moves col).length),
      ((ctx.q6Moves col).get i).1 = q) := by sorry

end

end EntryCover

end Reset

end Construction

end Tile
