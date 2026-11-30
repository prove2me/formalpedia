-- Prove2me | Theorems.hex_d1.hex_cc.Thm_SetCoverThreshold_SetCover_SCT_buildCNF_gap
-- name    : SetCoverThreshold.SetCover.SCT.buildCNF_gap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:52:00.939135+00:00
-- url     : https://prove2.me/theorems/d1ccb33a-6f2d-5b98-ae28-20b618f91538
-- title:
--   The degree reduction preserves a constant unsatisfiability gap
-- statement:
--   For every $B$ and $\varepsilon_0>0$ there is $\varepsilon>0$ such that for every 3CNF-$B$ formula $F$ (clauses of length at most 3, each variable in at most $B$ clauses): if at most a $(1-\varepsilon_0)$-fraction of the clauses of $F$ can be satisfied simultaneously, then at most a $(1-\varepsilon)$-fraction of the clauses of $\mathrm{buildCNF}(F)$ can be satisfied simultaneously.
--
--   **Formalization Note** Machines are the one-tape Turing machines of `CookPvsNP`; the encodings `encList`, `encPair`, `encBool`, `encUnary`, `encBits` are those of Complexitylib. The objects $\mathrm{qbound}$, $\mathrm{padQ}$, $\mathrm{mealy}$, $\mathrm{bpair}$, $\mathrm{rawInst}$, $\mathrm{buildCNF}$, … are defined in the platform definition `SetCoverThreshold_SetCover_SCT_Defs`.
-- source:
--   Feige 1998, A Threshold of ln n for Approximating Set Cover, J. ACM 45(4):634-652, Proposition 2.1.2, p. 638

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

theorem buildCNF_gap (B : ℕ) (ε₀ : ℝ) (hε₀ : 0 < ε₀) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ F, Is3CNFB B F → AtMostFracSat (1 - ε₀) F →
      AtMostFracSat (1 - ε) (buildCNF F) := by sorry

end SetCoverThreshold.SetCover.SCT
