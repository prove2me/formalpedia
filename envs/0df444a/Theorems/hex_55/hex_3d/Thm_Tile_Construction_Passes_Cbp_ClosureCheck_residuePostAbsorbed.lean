-- Prove2me | Theorems.hex_55.hex_3d.Thm_Tile_Construction_Passes_Cbp_ClosureCheck_residuePostAbsorbed
-- name    : Tile.Construction.Passes.Cbp.ClosureCheck.residuePostAbsorbed
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T08:56:42.724809+00:00
-- url     : https://prove2.me/theorems/553dca6c-4bf8-5158-9741-463e51b2a2df
-- title:
--   Lemma residuePostAbsorbed (Passes.Cbp.ClosureCheck)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Cbp.ClosureCheck.residuePostAbsorbed` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Cbp.ClosureCheck`). Source docstring: **F2**: every E post of the residue-one set of H.sel is a named E state. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Cbp/ClosureCheck.lean#L791

import Definitions.hex_04.hex_9e.Def_Tile_Construction_Passes_Cbp_InstalledClosure
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.ClosureCheck

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

open Tile.Construction.Platform.StaticContracts

open Tile.Construction.Passes.Cbp.InstalledClosure

theorem residuePostAbsorbed : ResiduePostAbsorbed := by sorry

end ClosureCheck

end Cbp

end Passes

end Construction

end Tile
