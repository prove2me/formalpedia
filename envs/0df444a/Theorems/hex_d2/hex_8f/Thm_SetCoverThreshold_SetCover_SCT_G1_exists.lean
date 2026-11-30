-- Prove2me | Theorems.hex_d2.hex_8f.Thm_SetCoverThreshold_SetCover_SCT_G1_exists
-- name    : SetCoverThreshold.SetCover.SCT.G1_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:51:59.900788+00:00
-- url     : https://prove2.me/theorems/d28fb1fa-0ec0-5c67-b3cd-532cc5e6d470
-- title:
--   Computing the partition-system request
-- statement:
--   For constants $C,t$ there is a polynomial-time computable function $G_1$ on bit strings such that for every bit string $y$ and every $p$,
--   $$G_1\big(\mathrm{bpair}(y,1^p)\big) = 1^p\,0\,1^{2^{\ell}},\qquad \ell = 2^t\cdot C\lfloor\log_2\lfloor\log_2 p\rfloor\rfloor .$$
--   This produces the unary request $(m,L)=(p,2^\ell)$ for the deterministic partition-system construction.
--
--   **Formalization Note** Machines are the one-tape Turing machines of `CookPvsNP`; the encodings `encList`, `encPair`, `encBool`, `encUnary`, `encBits` are those of Complexitylib. The objects $\mathrm{qbound}$, $\mathrm{padQ}$, $\mathrm{mealy}$, $\mathrm{bpair}$, $\mathrm{rawInst}$, $\mathrm{buildCNF}$, … are defined in the platform definition `SetCoverThreshold_SetCover_SCT_Defs`.
-- source:
--   Feige 1998, A Threshold of ln n for Approximating Set Cover, J. ACM 45(4):634-652, Section 4, choice of parameters, p. 644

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

theorem G1_exists (C t : ℕ) : ∃ G1 : List Bool → List Bool, ComputableInPolyTime G1 encBits encBits ∧
    ∀ (y : List Bool) (p : ℕ), G1 (bpair y (List.replicate p true)) = unaryPair p (2 ^ ell C t p) := by sorry

end SetCoverThreshold.SetCover.SCT
