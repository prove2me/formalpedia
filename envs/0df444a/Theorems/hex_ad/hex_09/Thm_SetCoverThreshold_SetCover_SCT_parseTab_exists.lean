-- Prove2me | Theorems.hex_ad.hex_09.Thm_SetCoverThreshold_SetCover_SCT_parseTab_exists
-- name    : SetCoverThreshold.SetCover.SCT.parseTab_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:51:53.474144+00:00
-- url     : https://prove2.me/theorems/ad0963d9-a740-57c2-a50c-c73750ae1894
-- title:
--   Polynomial-time parser for partition-system tables
-- statement:
--   There is a polynomial-time computable function $p_T$ from bit strings to lists of lists of natural numbers such that for every $k$ and every table $T$ with entries in $\{0,\dots,k-1\}$,
--   $$p_T\big(\mathrm{tbits}(T)\big) = T,$$
--   where $\mathrm{tbits}$ is the bit code of the table encoding used by the partition-system construction (separator $0$, entry $j$ as $1\,1^j\,0$).
--
--   **Formalization Note** Machines are the one-tape Turing machines of `CookPvsNP`; the encodings `encList`, `encPair`, `encBool`, `encUnary`, `encBits` are those of Complexitylib. The objects $\mathrm{qbound}$, $\mathrm{padQ}$, $\mathrm{mealy}$, $\mathrm{bpair}$, $\mathrm{rawInst}$, $\mathrm{buildCNF}$, … are defined in the platform definition `SetCoverThreshold_SetCover_SCT_Defs`.
-- source:
--   Feige 1998, A Threshold of ln n for Approximating Set Cover, J. ACM 45(4):634-652, Section 4, partition systems, p. 644

import Definitions.hex_7e.hex_be.Def_SetCoverThreshold_SetCover_SCT_Defs
import Definitions.hex_00.hex_9d.Def_SetCoverThreshold_SetCover_Reduction
import Definitions.hex_11.hex_5c.Def_SetCoverThreshold_SetCover_Theorem44
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime
import Definitions.hex_e2.hex_c7.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_List
import Definitions.hex_39.hex_ac.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Pair
import Definitions.hex_a1.hex_1a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Bool
import Definitions.hex_07.hex_e0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Unary

set_option autoImplicit false

namespace SetCoverThreshold.SetCover.SCT

open CookPvsNP Turing.MultiTapeTM

theorem parseTab_exists : ∃ pT : List Bool → List (List ℕ),
    ComputableInPolyTime pT encBits (encList (encList encUnary)) ∧
      ∀ (k : ℕ) (T : List (List (Fin k))), pT (tbits T) = T.map (List.map Fin.val) := by sorry

end SetCoverThreshold.SetCover.SCT
