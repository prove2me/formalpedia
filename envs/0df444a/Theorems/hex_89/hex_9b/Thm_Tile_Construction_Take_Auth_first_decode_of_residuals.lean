-- Prove2me | Theorems.hex_89.hex_9b.Thm_Tile_Construction_Take_Auth_first_decode_of_residuals
-- name    : Tile.Construction.Take.Auth.first_decode_of_residuals
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T16:59:43.7477+00:00
-- url     : https://prove2.me/theorems/899b5c6d-4667-5b8d-8209-c6ddcc06dd7c
-- title:
--   Lemma first_decode_of_residuals (Take.Auth)
-- statement:
--   Auxiliary lemma `Tile.Construction.Take.Auth.first_decode_of_residuals` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Take.Auth`). Source docstring: **The conclusion of `first_decode_legality` for one event** from the lane-C classification statements and the single lane-(A) residual `hTravel`: every receiver fed by an earlier TRAVEL route has an encoded source already represented before the event. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Take/Auth.lean#L265

import Definitions.hex_f6.hex_87.Def_Tile_Construction_Invariant_FirstDecodeReduced_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Take.Auth

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Native.CommitDecoder

open Tile.Construction.Native.CommitLegal

open Tile.Construction.Encoding.SideEncoder (bindingSet)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent Tile.Construction.Invariant.SourceAncestry

open Tile.Construction.Invariant.FirstDecodeLocal Tile.Construction.Invariant.FirstDecodeChronology Tile.Construction.Invariant.ReceiverInput

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)

theorem first_decode_of_residuals (htemp : code.temperature = 1)
    {certificate : Certificate} (valid : Valid certificate)
    (hclass : TakeClassification code hcode hseed) (hseedNo : SeedNoTakePrime code hcode hseed)
    (hnoSeed : NoSeedCentreBirth code hcode hseed)
    {before after : (simulator code hcode hseed).State}
    (event : (simulator code hcode hseed).OneStepEvent before after)
    (hbefore : (simulator code hcode hseed).Producible before)
    {history : SourceHistory code hcode hseed after} {raw : RawSkeleton history}
    (ancestry : AuthenticatedAncestry raw)
    (hTravel : ∀ (src : history.NonseedOccurrence) (context : ReceiverContext code)
      (index : Fin (context.cdMoves hcode hseed).length),
      (ancestry.registration src).source = .receiver context (.cd index) →
      TravelOrigin ancestry src context.original.bits →
      SourceEncoded code hcode hseed before context)
    (x : Position 2) (tile : TileType 2 (GluePort code.Label))
    (h0 : (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
        before.1 x = none)
    (h1 : (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
        after.1 x =
      some tile)
    (alpha : (code.system hcode).State)
    (hα : alpha.1 =
      (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
          before.1) :
    (code.system hcode).CanAttach alpha x tile := by sorry

end Auth

end Take

end Construction

end Tile
