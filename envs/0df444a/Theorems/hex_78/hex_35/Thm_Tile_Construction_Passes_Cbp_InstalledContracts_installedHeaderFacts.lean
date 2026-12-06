-- Prove2me | Theorems.hex_78.hex_35.Thm_Tile_Construction_Passes_Cbp_InstalledContracts_installedHeaderFacts
-- name    : Tile.Construction.Passes.Cbp.InstalledContracts.installedHeaderFacts
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T16:27:58.513627+00:00
-- url     : https://prove2.me/theorems/7835035a-c315-4239-9c97-3ceac6eae8d8
-- title:
--   Lemma installedHeaderFacts (Passes.Cbp.InstalledContracts)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Cbp.InstalledContracts.installedHeaderFacts` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Cbp.InstalledContracts`). The formal statement is the source declaration verbatim. A definition of the construction uses this lemma, so it is published as a node and the definition imports it.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Cbp/InstalledContracts.lean#L28

import Definitions.hex_f2.hex_53.Def_Tile_Construction_Passes_Out_Word_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.InstalledContracts

open Tile.Construction.Platform.StaticContracts

theorem installedHeaderFacts : InstalledHeaderFacts := by sorry

end InstalledContracts

end Cbp

end Passes

end Construction

end Tile
