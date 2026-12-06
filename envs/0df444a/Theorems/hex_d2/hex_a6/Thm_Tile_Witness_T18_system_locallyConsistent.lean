-- Prove2me | Theorems.hex_d2.hex_a6.Thm_Tile_Witness_T18_system_locallyConsistent
-- name    : Tile.Witness.T18.system_locallyConsistent
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:58:24.6173+00:00
-- url     : https://prove2.me/theorems/d2a66bac-2121-4556-88f3-27041b00b948
-- title:
--   The witness system $\mathcal T_{18}$ of Figure 4 is locally consistent
-- statement:
--   $\mathcal T_{18}$ is the two-dimensional temperature-2 system of Figure 4: 18 tile types over the 16 glue labels $g_1,\dots,g_{16}$, where $g_{11}$ and $g_{14}$ have strength 1 and all other glues strength 2, with a single seed tile at the origin. Two one-tile-wide arms grow from the seed to nondeterministically chosen lengths, each arm grows a finger, and only if the two arms have equal length does the keystone attach cooperatively (by its two strength-1 glues), followed by the flagpole and the flag.
--
--   The system $\mathcal T_{18}$ is locally consistent in the sense of Doty et al. (reference [18] of the paper):
--
--   $$\mathrm{LC}(\mathcal T_{18}),$$
--
--   which means that both of the following hold.
--
--   1. Exact-threshold growth: for every producible assembly $\alpha$ of $\mathcal T_{18}$ (finite or infinite), every position $p$ and every tile type $t$ that can attach to $\alpha$ at $p$, the total strength of the bonds that $t$ forms with $\alpha$ at $p$ equals the temperature $2$.
--   2. No glue mismatches: in every producible assembly of $\mathcal T_{18}$, any two face-adjacent tiles expose the same glue port on their common face (both blank or the same label).
--
--   The paper states this in one sentence, as the reason why the proof of Theorem 1.1 also yields Theorem 1.5. It is the membership fact that places $\mathcal T_{18}$ in the locally consistent target classes of the Theorem 1.5 nodes.
--
--   The paper takes local consistency from reference [18] without restating it. Here a glue port is either blank or a label, and a mismatch is any pair of face-adjacent tiles whose ports on the common face differ, so a blank face against a labelled face also counts as a mismatch; this is the stricter of the readings in use (some later papers forbid only two different non-blank glues). A stricter reading makes the class of locally consistent systems smaller, so an impossibility statement for that class is at least as strong as under the weaker reading, and $\mathcal T_{18}$ satisfies the stricter one.
--
--   **Formalization Note** Both conditions quantify over all producible assemblies, including results of infinite assembly sequences.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), p. 5, remark before Theorem 1.5 ("the TAS T shown to be un-simulatable at temperature 1 in the proof of Theorem 1.1 is locally consistent"), lines 2-7 of p. 5; footnote 4, lines 42-43 of p. 13; the system T of Section 3.3 and Figure 4, p. 18 lines 1-7 and 27-35; Lean: tile 142ce52f3, Tile/Witness/T18/Properties.lean:340.

import Definitions.hex_6c.hex_fd.Def_Tile_ATAM_LocalConsistency
import Definitions.hex_55.hex_90.Def_Tile_Witness_T18_Table
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Tile

namespace Witness

namespace T18

open ATAM

theorem system_locallyConsistent : system.LocallyConsistent := by sorry

end T18

end Witness

end Tile
