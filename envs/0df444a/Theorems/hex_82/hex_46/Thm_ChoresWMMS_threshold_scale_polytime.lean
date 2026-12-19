-- Prove2me | Theorems.hex_82.hex_46.Thm_ChoresWMMS_threshold_scale_polytime
-- name    : ChoresWMMS.threshold_scale_polytime
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:22:38.85155+00:00
-- url     : https://prove2.me/theorems/82460e7e-d609-5264-a924-d0e523196bee
-- title:
--   Polytime rescaling $\mu_i\mapsto\min(\alpha,c)\,\mu_i$ of encoded thresholds
-- statement:
--   Exact rational rescaling of thresholds, as a polynomial-time machine (a step of Theorem 2's algorithm in Appendix A.2, with $\alpha$ capped at a constant $c$).
--
--   Fix a rational $c$. There is a function $S_c$ on bit strings, polynomial-time computable on Cook's one-tape Turing machine, such that for every rational instance $I$ with agents $1,\dots,n$, every rational $\alpha$ and all rationals $\mu_1,\dots,\mu_n$:
--   $$
--   S_c\big(\langle I\rangle\langle\alpha\rangle\langle\mu_1\rangle\cdots\langle\mu_n\rangle\big)=\langle I\rangle\,\langle\min(\alpha,c)\,\mu_1\rangle\cdots\langle\min(\alpha,c)\,\mu_n\rangle .
--   $$
--
--   It turns WMMS estimates $\mu_i$ into the right-hand sides $\min(\alpha,c)\,\mu_i$ of the assignment LP. It involves only parsing the self-delimiting codes, one comparison and $n$ rational multiplications (with reduction to lowest terms), all polynomial in the bit length.
--
--   **Formalization Note** `encRat` writes a rational in lowest terms, so the machine must normalize products by a gcd computation.
-- source:
--   arXiv:2510.06581v2, Appendix A.2 (pp. 29-30): specifying the right-hand sides alpha(1+eps/2alpha)WMMS_i of the second LP (p. 30), with alpha capped (see the theorem_2 sketch).

import Definitions.hex_21.hex_44.Def_ChoresWMMS_Complexity

namespace ChoresWMMS

open RatInstance

theorem threshold_scale_polytime (c : ℚ) :
    ∃ Sc : List Bool → List Bool, CookPvsNP.PolyTimeComputable Sc ∧
      ∀ (I : RatInstance) (α : ℚ) (μ : Fin (I.nPred + 1) → ℚ),
        Sc (I.code ++ encRat α ++ (List.finRange (I.nPred + 1)).flatMap (fun i => encRat (μ i))) =
          I.code ++ (List.finRange (I.nPred + 1)).flatMap (fun i => encRat (min α c * μ i)) := by sorry

end ChoresWMMS
