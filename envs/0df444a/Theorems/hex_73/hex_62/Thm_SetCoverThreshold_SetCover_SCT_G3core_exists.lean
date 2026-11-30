-- Prove2me | Theorems.hex_73.hex_62.Thm_SetCoverThreshold_SetCover_SCT_G3core_exists
-- name    : SetCoverThreshold.SetCover.SCT.G3core_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:52:01.030347+00:00
-- url     : https://prove2.me/theorems/7362d397-6efa-5b3c-983f-cf7d5fe856b3
-- title:
--   The final threshold test is polynomial-time computable
-- statement:
--   For constants $C,t,k,\mathrm{Num},D$ there is a polynomial-time computable function $G$ such that for every raw formula $cl$ with $M$ clauses, every $p$, table $T$ with $m'$ rows and every $v$,
--   $$G(cl,p,T,v) = \Big[\,D\,v < k\cdot\big(\lfloor 3M/5\rfloor^{\ell/2} M^{\ell/2}\big)\cdot \mathrm{Num}\cdot\lfloor\log_2 m'\rfloor\,\Big],\qquad \ell = 2^t C\lfloor\log_2\lfloor\log_2 p\rfloor\rfloor .$$
--   For a 3CNF-5 formula, $\lfloor 3M/5\rfloor^{\ell/2}M^{\ell/2}$ is the number of questions of the $\ell$-fold proof system, so this is the comparison of the approximate cover size with the threshold $k Q \cdot (\mathrm{Num}/D)\log_2 m'$.
--
--   **Formalization Note** Machines are the one-tape Turing machines of `CookPvsNP`; the encodings `encList`, `encPair`, `encBool`, `encUnary`, `encBits` are those of Complexitylib. The objects $\mathrm{qbound}$, $\mathrm{padQ}$, $\mathrm{mealy}$, $\mathrm{bpair}$, $\mathrm{rawInst}$, $\mathrm{buildCNF}$, … are defined in the platform definition `SetCoverThreshold_SetCover_SCT_Defs`.
-- source:
--   Feige 1998, A Threshold of ln n for Approximating Set Cover, J. ACM 45(4):634-652, Section 4, proof of Theorem 4.4, p. 646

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

/-- the final decision on raw data. -/
theorem G3core_exists (C t k Num D : ℕ) :
    ∃ G : (List (List (Bool × ℕ)) × ℕ × List (List ℕ) × ℕ) → List Bool,
      ComputableInPolyTime G (encPair (encList (encList (encPair encBool encUnary))) (encPair encUnary (encPair (encList (encList encUnary)) encUnary))) encBits ∧
      ∀ cl p T v, G (cl, p, T, v) =
        [decide (D * v < k * ((3 * cl.length / 5) ^ (ell C t p / 2) * cl.length ^ (ell C t p / 2)) *
          Num * Nat.log 2 T.length)] := by sorry

end SetCoverThreshold.SetCover.SCT
