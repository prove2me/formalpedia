-- Prove2me | Theorems.hex_84.hex_35.Thm_Tile_Construction_Family_CodebookPremisesProved_q6eCodebookGate3
-- name    : Tile.Construction.Family.CodebookPremisesProved.q6eCodebookGate3
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:19:18.466697+00:00
-- url     : https://prove2.me/theorems/8435f289-fba6-53ea-87e1-fd7b4a112b30
-- title:
--   Lemma q6eCodebookGate3 (Family.CodebookPremisesProved)
-- statement:
--   Auxiliary lemma `Tile.Construction.Family.CodebookPremisesProved.q6eCodebookGate3` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Family.CodebookPremisesProved`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/CodebookPremisesProved.lean#L52

import Definitions.hex_15.hex_c2.Def_Tile_Construction_Family_FChainLft_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Family.CodebookPremisesProved

theorem q6eCodebookGate3 : Tile.Construction.Family.GateFibre3.Q6ECodebookGate := by sorry

end CodebookPremisesProved

end Family

end Construction

end Tile
