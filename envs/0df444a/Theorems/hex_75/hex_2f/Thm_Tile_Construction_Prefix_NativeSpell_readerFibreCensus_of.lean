-- Prove2me | Theorems.hex_75.hex_2f.Thm_Tile_Construction_Prefix_NativeSpell_readerFibreCensus_of
-- name    : Tile.Construction.Prefix.NativeSpell.readerFibreCensus_of
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T15:05:46.482591+00:00
-- url     : https://prove2.me/theorems/752fab84-6b46-4436-aa6e-0c5f1eb62704
-- title:
--   Lemma readerFibreCensus_of (Prefix.NativeSpell)
-- statement:
--   Auxiliary lemma `Tile.Construction.Prefix.NativeSpell.readerFibreCensus_of` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Prefix.NativeSpell`). Source docstring: **The reader fibre census** from the three named generated-table facts (`Tile.Construction.Prefix.ReaderCensus.ReaderTables`: the SELECT codebooks namespaced, the Q6E codebook `ZLabel`-stemmed, the 74 literal LEG keys spelled `c43-word-`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/NativeSpell.lean#L174

import Definitions.hex_46.hex_83.Def_Tile_Construction_Prefix_EvenStationForeign_grp
import Definitions.hex_62.hex_10.Def_Tile_Construction_Prefix_ReceiverCentre_grp
import Definitions.hex_cd.hex_ed.Def_Tile_Construction_Seed_StaticFacts
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Prefix.NativeSpell

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3)

open Tile.Construction.Model.PayloadScale (r5C r5M)

section Fibre

open Tile.Construction.Model.ServiceInstallLayout (incoming destination readerCell gateCell sideStep)

open Tile.Construction.Seed.StaticFacts (Y₀)

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
  (scalePred : ℕ) (decoder : List (Option ℕ))

end Fibre

theorem readerFibreCensus_of (h : Tile.Construction.Prefix.ReaderCensus.ReaderTables) :
    ReaderFibreCensus := by sorry

end NativeSpell

end Prefix

end Construction

end Tile
