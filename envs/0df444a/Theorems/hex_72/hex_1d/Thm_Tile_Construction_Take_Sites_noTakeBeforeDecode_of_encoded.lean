-- Prove2me | Theorems.hex_72.hex_1d.Thm_Tile_Construction_Take_Sites_noTakeBeforeDecode_of_encoded
-- name    : Tile.Construction.Take.Sites.noTakeBeforeDecode_of_encoded
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:38:01.093181+00:00
-- url     : https://prove2.me/theorems/721d6f41-79e3-4c10-8082-9b396ca868f3
-- title:
--   Lemma noTakeBeforeDecode_of_encoded (Take.Sites)
-- statement:
--   Auxiliary lemma `Tile.Construction.Take.Sites.noTakeBeforeDecode_of_encoded` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Take.Sites`). Source docstring: **An actual semantic TAKE decodes its sender**, from lane (A)'s input encoding alone. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Take/Sites.lean#L292

import Definitions.hex_d4.hex_0d.Def_Tile_Construction_Progress_CaseEntrySf_grp
import Definitions.hex_db.hex_54.Def_Tile_Construction_Take_Decode_grp
import Definitions.hex_40.hex_8b.Def_Tile_Construction_Take_PrimeRecognition
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Take.Sites

open Tile.Geometry Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.Select (encF enc sig rowF render_eq_rowF Framed)

open Tile.Construction.Select.PrefixEffect (semanticTake)

open Tile.Construction.Take.PrimeRecognition (SemanticTakePrefix HselTakePrefix CanonicalTakePrefix)

open Tile.Construction.Select.SiteIndex (bits bits_cons bits_append bits_nil len_flagSyms)

open Tile.Construction.Prefix.Source

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

theorem noTakeBeforeDecode_of_encoded {hseed : code.seed.length = 1}
    (enc : Tile.Construction.Take.Decode.CdInputEncoded code hcode hseed) :
    Tile.Construction.Progress.CaseEntry.NoTakeBeforeDecode code hcode hseed := by sorry

end Sites

end Take

end Construction

end Tile
