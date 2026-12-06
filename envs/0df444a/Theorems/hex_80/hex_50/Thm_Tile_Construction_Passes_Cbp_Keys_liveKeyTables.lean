-- Prove2me | Theorems.hex_80.hex_50.Thm_Tile_Construction_Passes_Cbp_Keys_liveKeyTables
-- name    : Tile.Construction.Passes.Cbp.Keys.liveKeyTables
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T08:46:18.168584+00:00
-- url     : https://prove2.me/theorems/80502254-5049-5d3b-8bf9-64254ca6730b
-- title:
--   Lemma liveKeyTables (Passes.Cbp.Keys)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Cbp.Keys.liveKeyTables` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Cbp.Keys`). Source docstring: Paper C4 on all eight actual installed station tables. The numeric inverse comes from the source interval identity; names use the existing independent source-spelling injectivity proofs. The formal statement is the source declaration verbatim. A definition of the construction uses this lemma, so it is published as a node and the definition imports it.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Cbp/Keys.lean#L172

import Definitions.hex_6c.hex_89.Def_Tile_Construction_Platform_StaticContracts
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.Keys

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

open Tile.Construction.Platform.StaticContracts

open Tile.Construction.Select.Select (Data)

theorem liveKeyTables : InstalledCbp.LiveKeyTables := by sorry

end Keys

end Cbp

end Passes

end Construction

end Tile
