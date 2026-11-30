-- Prove2me | Theorems.hex_6b.hex_4d.Thm_SetCoverThreshold_SetCover_SCT_qp_comp_poly
-- name    : SetCoverThreshold.SetCover.SCT.qp_comp_poly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:51:58.52313+00:00
-- url     : https://prove2.me/theorems/6b4d707d-b786-5e5c-839a-37747b61b573
-- title:
--   Quasi-polynomial time is closed under polynomial-time post-processing
-- statement:
--   Let $f$ be computable by a one-tape machine within $\mathrm{qbound}(c,|x|)=|x|^{c(\lfloor\log_2\lfloor\log_2|x|\rfloor\rfloor+1)}+c$ steps for some constant $c$ (quasi-polynomial time), and let $g$ be polynomial-time computable. Then $g\circ f$ is again computable within $\mathrm{qbound}(c',|x|)$ steps for some constant $c'$.
--
--   This closure property lets one build a $\mathrm{TIME}(n^{O(\log\log n)})$ decider by first padding the input to quasi-polynomial length and then running a polynomial-time procedure on the padded input.
--
--   **Formalization Note** Machines are the one-tape Turing machines of `CookPvsNP`; the encodings `encList`, `encPair`, `encBool`, `encUnary`, `encBits` are those of Complexitylib. The objects $\mathrm{qbound}$, $\mathrm{padQ}$, $\mathrm{mealy}$, $\mathrm{bpair}$, $\mathrm{rawInst}$, $\mathrm{buildCNF}$, … are defined in the platform definition `SetCoverThreshold_SetCover_SCT_Defs`.
-- source:
--   Feige 1998, A Threshold of ln n for Approximating Set Cover, J. ACM 45(4):634-652, Section 1, class TIME(n^{O(log log n)}), p. 636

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

theorem qp_comp_poly {S T U : Type} (f : List S → List T) (g : List T → List U)
    (hf : QPComputable f) (hg : PolyTimeComputable g) : QPComputable (g ∘ f) := by sorry

end SetCoverThreshold.SetCover.SCT
