-- Prove2me | Theorems.hex_c1.hex_d2.Thm_Tile_Construction_Passes_Fup_G4SpellInj_inj_shRet
-- name    : Tile.Construction.Passes.Fup.G4SpellInj.inj_shRet
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-22T23:28:02.984665+00:00
-- url     : https://prove2.me/theorems/c1d2493c-3c0e-46e9-ae72-e2f8eed4f068
-- title:
--   Lemma inj_shRet (Passes.Fup.G4SpellInj)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Fup.G4SpellInj.inj_shRet` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Fup.G4SpellInj`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fup/G4SpellInj.lean#L514

import Definitions.hex_aa.hex_d1.Def_Tile_Construction_Passes_Fan_SpellInj
import Definitions.hex_f4.hex_66.Def_Tile_Construction_Passes_Fup_G4SpellInj
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4SpellInj

open Tile.Construction.Passes.Lift.Lift1J (Parity LL GLab)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Fup.TemplateTables (FLab idS)

open Tile.Construction.Passes.Fup.TypedFamily (FupLab bodyL bodyR nb tup stTok stName keyName rl fm fanBody fanLnBody)

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort paritySpell bitSpell storeEdgeSpell)

open Tile.Construction.Passes.Fan.SpellInj (Fld Apart sepChars)

section Peel

end Peel

theorem inj_shRet (j : Fin 9) (p : Parity) (b : Bool) (n k : ℕ) (g : Fam)
    (h : spellFam (.shRet j p b n k) = spellFam g) :
    Fam.shRet j p b n k = g := by sorry

end G4SpellInj

end Fup

end Passes

end Construction

end Tile
