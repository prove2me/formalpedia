-- Prove2me | Theorems.hex_90.hex_8d.Thm_WatsonPseudodeterminism_MASeparation_LB_iter_step
-- name    : WatsonPseudodeterminism.MASeparation.LB.iter_step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T02:22:37.494694+00:00
-- url     : https://prove2.me/theorems/908dceb1-9370-5928-b015-54d1285ce5ff
-- title:
--   One iteration of the §4 process
-- statement:
--   Let $n=r^2$ with $r\ge10^4$ even, $24\le d\le r/100$, and let $F'$ admit good approximating protocols of depth $d$ with error $0.01$ on valid inputs. If the state $(t,z,s,R,k)$ satisfies the invariant and $|z_\leftarrow|>n/6$, then there is a new state satisfying the invariant, either with $t$ replaced by $t+1$ (a safe iteration: $r=\sqrt n$ ones of $z_\leftarrow$ are flipped to zeros) or with the same $t$ and a structure of strictly larger width (an unsafe iteration).
-- source:
--   Watson, Pseudodeterminism and MA != NP^BPP in Communication Complexity, STOC 2027 submission #13, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/13.pdf, §4 iterative phase: unsafe and safe iterations (pp. 12-14)

import Definitions.hex_2a.hex_1d.Def_WatsonPD_LB

namespace WatsonPseudodeterminism.MASeparation.LB

open WatsonPseudodeterminism.MASeparation

/-- One iteration of §4 (safe: √n ones of z_left become zeros and t increases; unsafe:
z is unchanged and the width strictly increases), preserving the invariant. -/
theorem iter_step (r d : ℕ) (hr : 10 ^ 4 ≤ r) (hreven : Even r) (hd1 : 24 ≤ d) (hd2 : (d : ℝ) ≤ r / 100)
    (F' : BlockInput (gadgetLength (r * r)) (r * r) → BlockInput (gadgetLength (r * r)) (r * r) → Bool)
    (hA : GoodApprox d F' (ValidSet (r * r)) 0.01)
    (t : ℕ) (z : Fin (r * r) → Bool) (s : GadgetStructure (gadgetLength (r * r)) (r * r))
    (R : GadgetRectangle (gadgetLength (r * r)) (r * r)) (k : ℝ)
    (hinv : IterInv r d F' t z s R k)
    (hleft : ((r * r : ℕ) : ℝ) / 6 < (leftWeight z : ℝ)) :
    ∃ (z' : Fin (r * r) → Bool) (s' : GadgetStructure (gadgetLength (r * r)) (r * r))
      (R' : GadgetRectangle (gadgetLength (r * r)) (r * r)) (k' : ℝ),
      IterInv r d F' (t + 1) z' s' R' k' ∨
        (IterInv r d F' t z' s' R' k' ∧ s.width < s'.width) := by sorry

end WatsonPseudodeterminism.MASeparation.LB
