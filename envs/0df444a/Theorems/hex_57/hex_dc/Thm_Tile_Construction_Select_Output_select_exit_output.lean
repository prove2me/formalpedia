-- Prove2me | Theorems.hex_57.hex_dc.Thm_Tile_Construction_Select_Output_select_exit_output
-- name    : Tile.Construction.Select.Output.select_exit_output
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T12:33:21.349987+00:00
-- url     : https://prove2.me/theorems/57dceb46-a907-5c18-96a0-7beb1258163a
-- title:
--   Lemma select_exit_output (Select.Output)
-- statement:
--   Auxiliary lemma `Tile.Construction.Select.Output.select_exit_output` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Select.Output`). Source docstring: **W5 (SelectPathSemantic).** The live exit of the even SELECT table on the SELECT input `rowWord dig cb probe p s` of a framed content writes the stage-0 word of that content, with T on some ordinal `j` of the LIVE segment. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/Output.lean#L485

import Definitions.hex_c7.hex_f8.Def_Tile_Construction_Passes_Delay_StationParents_grp
import Definitions.hex_bb.hex_85.Def_Tile_Construction_Select_Payload
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Select.Output

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Select.Select

open Tile.Construction.Select.PrefixEffect

open Tile.Construction.Encoding.SelectionAutomaton (Act)

open Tile.Construction.Passes.Out.CarriedWord (Sym SState selectStep scanO)

open Tile.Construction.Passes.Out.CarriedWord (flagSyms segSyms recSyms recsFrom render preSyms postSyms segsOf selInMarks)

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

theorem select_exit_output {word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion}
    {side : Fin 4} {odd : Bool}
    (exit : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit word side odd 3)
        (hodd : odd = false)
    (dig : Bool × Bool) (cb : List (List (Bool × Bool))) (probe : List Bool) (p : ℕ) (s : Fin 4)
    (hp : 1 ≤ p ∧ p ≤ code.tiles.length)
    (hfr : Framed (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb
        probe))
    (hw : word.bits = Tile.Construction.Select.Payload.rowWord code hcode dig cb probe p s) :
    ∃ j, j < ((Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb
        probe).tab p s).length ∧
      exit.output = true :: Tile.Construction.Select.SiteIndex.bits (render
        (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe)
        (Tile.Construction.Passes.Out.CarriedWord.stage (p, s) j code.tiles.length 0)) := by sorry

end Output

end Select

end Construction

end Tile
