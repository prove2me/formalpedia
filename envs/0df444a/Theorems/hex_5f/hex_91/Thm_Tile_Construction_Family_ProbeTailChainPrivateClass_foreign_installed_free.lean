-- Prove2me | Theorems.hex_5f.hex_91.Thm_Tile_Construction_Family_ProbeTailChainPrivateClass_foreign_installed_free
-- name    : Tile.Construction.Family.ProbeTailChainPrivateClass.foreign_installed_free
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T06:54:17.167075+00:00
-- url     : https://prove2.me/theorems/5f912e17-71f3-43cb-a311-74251156df80
-- title:
--   Lemma foreign_installed_free (Family.ProbeTailChainPrivateClass)
-- statement:
--   Auxiliary lemma `Tile.Construction.Family.ProbeTailChainPrivateClass.foreign_installed_free` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Family.ProbeTailChainPrivateClass`). Source docstring: The other eighteen actual installed schemas, including RACE55, contain no private CHAIN label. This conclusion includes all frames and side parameters. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/ProbeTailChainPrivateClass.lean#L62

import Definitions.hex_c9.hex_01.Def_Tile_Construction_Family_ProbeTailChainPrivateClass
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Family.ProbeTailChainPrivateClass

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA

open Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet

open Tile.Construction.Family.OwnedFamCbp

open Tile.Construction.Family.ProbeTailOwnForeign (drpStems q6dStems)

theorem foreign_installed_free (k : Inv.Fam) (hk : ¬ Residual k) :
    Free ChainCls (InstInv.family k) := by sorry

end ProbeTailChainPrivateClass

end Family

end Construction

end Tile
