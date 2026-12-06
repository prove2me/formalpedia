-- Prove2me | Theorems.hex_c8.hex_99.Thm_Tile_Construction_Passes_Cbp_InstalledClosure_parityTable_untaken
-- name    : Tile.Construction.Passes.Cbp.InstalledClosure.parityTable_untaken
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T18:15:35.249738+00:00
-- url     : https://prove2.me/theorems/c899e776-d410-51c1-9656-0def13c83b94
-- title:
--   Lemma parityTable_untaken (Passes.Cbp.InstalledClosure)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Cbp.InstalledClosure.parityTable_untaken` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Cbp.InstalledClosure`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Cbp/InstalledClosure.lean#L122

import Definitions.hex_04.hex_9e.Def_Tile_Construction_Passes_Cbp_InstalledClosure
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.InstalledClosure

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SelectionAutomaton (Act)

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

open Tile.Construction.Platform.StaticContracts

open Tile.Construction.Passes.Cbp.Residue

theorem parityTable_untaken (side : Fin 4) (odd : Bool) :
    lookupCode (parityTable side odd).selCode (phFin,sig untaken) = some 1173 := by sorry

end InstalledClosure

end Cbp

end Passes

end Construction

end Tile
