-- Prove2me | Theorems.hex_a3.hex_6e.Thm_SetCoverThreshold_SetCover_SCT_mealy_polyTime
-- name    : SetCoverThreshold.SetCover.SCT.mealy_polyTime
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:52:00.997156+00:00
-- url     : https://prove2.me/theorems/a36e30b1-8c8a-55a4-a8d8-59dad48bb178
-- title:
--   Finite-state transducers are polynomial-time computable
-- statement:
--   Let $A$, $B$, $Q$ be finite types, $q_0\in Q$, and $\delta : Q\times A\to Q\times B^*$ a transition function. The Mealy transducer $\mathrm{mealy}(\delta,q_0)$ reads the input word letter by letter, updating its state and appending the emitted blocks to the output. It is polynomial-time computable by a one-tape machine.
--
--   This provides cheap translations between the alphabets of the different stages of the reduction (bit codes, CNF symbols, table symbols).
--
--   **Formalization Note** Machines are the one-tape Turing machines of `CookPvsNP`; the encodings `encList`, `encPair`, `encBool`, `encUnary`, `encBits` are those of Complexitylib. The objects $\mathrm{qbound}$, $\mathrm{padQ}$, $\mathrm{mealy}$, $\mathrm{bpair}$, $\mathrm{rawInst}$, $\mathrm{buildCNF}$, … are defined in the platform definition `SetCoverThreshold_SetCover_SCT_Defs`.
-- source:
--   Feige 1998, A Threshold of ln n for Approximating Set Cover, J. ACM 45(4):634-652, general fact used in Section 4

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

theorem mealy_polyTime {A B Q : Type} [Fintype A] [Fintype B] [Fintype Q] [DecidableEq A]
    [DecidableEq B] [DecidableEq Q] (δ : Q → A → Q × List B) (q₀ : Q) :
    PolyTimeComputable (mealy δ q₀) := by sorry

end SetCoverThreshold.SetCover.SCT
