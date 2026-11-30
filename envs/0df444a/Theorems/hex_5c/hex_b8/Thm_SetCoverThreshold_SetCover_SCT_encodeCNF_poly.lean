-- Prove2me | Theorems.hex_5c.hex_b8.Thm_SetCoverThreshold_SetCover_SCT_encodeCNF_poly
-- name    : SetCoverThreshold.SetCover.SCT.encodeCNF_poly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:52:01.073125+00:00
-- url     : https://prove2.me/theorems/5cb80c2a-0855-5ac7-b9d5-632f1e238a51
-- title:
--   The bit code of a CNF formula is polynomial-time computable
-- statement:
--   The map $F\mapsto \mathrm{bits}(\mathrm{enc}(F))$, sending a raw CNF formula to the 2-bit code of its Cook encoding, is polynomial-time computable with respect to the Complexitylib encodings.
--
--   **Formalization Note** Machines are the one-tape Turing machines of `CookPvsNP`; the encodings `encList`, `encPair`, `encBool`, `encUnary`, `encBits` are those of Complexitylib. The objects $\mathrm{qbound}$, $\mathrm{padQ}$, $\mathrm{mealy}$, $\mathrm{bpair}$, $\mathrm{rawInst}$, $\mathrm{buildCNF}$, … are defined in the platform definition `SetCoverThreshold_SetCover_SCT_Defs`.
-- source:
--   Feige 1998, A Threshold of ln n for Approximating Set Cover, J. ACM 45(4):634-652, Cook encoding of CNF formulas, used in Section 2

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

theorem encodeCNF_poly :
    ComputableInPolyTime (fun F : CNF => (encodeCNF F).flatMap satBits) (encList (encList (encPair encBool encUnary))) encBits := by sorry

end SetCoverThreshold.SetCover.SCT
