-- Prove2me | Theorems.hex_6a.hex_92.Thm_WatsonPseudodeterminism_MASeparation_LB_preprocess
-- name    : WatsonPseudodeterminism.MASeparation.LB.preprocess
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T02:22:35.270595+00:00
-- url     : https://prove2.me/theorems/6a92ce7d-5d13-5ba9-939a-2455f7ab2540
-- title:
--   Preprocessing phase of §4
-- statement:
--   Let $n=r^2$ with $r\ge10^4$ even, $24\le d\le r/100$, $z=1^{n/2}0^{n/2}$. Suppose $|F'^{-1}(1)\cap S^n_z|\ge2^{-d}|S^n_z|$ and $F'$ admits good approximating protocols of depth $2d^2$ with error $0.01\cdot2^{-d}$ on valid inputs (the majority-amplified witness). Then there is an initial state $(s,R,k)$ satisfying the invariant of the iterative phase with $t=0$ and $z=1^{n/2}0^{n/2}$.
-- source:
--   Watson, Pseudodeterminism and MA != NP^BPP in Communication Complexity, STOC 2027 submission #13, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/13.pdf, §4 preprocessing phase (pp. 11-12)

import Definitions.hex_2a.hex_1d.Def_WatsonPD_LB

namespace WatsonPseudodeterminism.MASeparation.LB

open WatsonPseudodeterminism.MASeparation

/-- The preprocessing phase of §4: from a witness whose accepting set has density 2^{-d} in
the slice of z = 1^{n/2}0^{n/2} and its majority-amplified version, obtain the initial state. -/
theorem preprocess (r d : ℕ) (hr : 10 ^ 4 ≤ r) (hreven : Even r) (hd1 : 24 ≤ d) (hd2 : (d : ℝ) ≤ r / 100)
    (F' : BlockInput (gadgetLength (r * r)) (r * r) → BlockInput (gadgetLength (r * r)) (r * r) → Bool)
    (hdense : (2 : ℝ) ^ (-(d : ℝ)) *
        ((slice (fullRectangle (gadgetLength (r * r)) (r * r)) (zeroOne (r * r))).card : ℝ) ≤
      (((slice (fullRectangle (gadgetLength (r * r)) (r * r)) (zeroOne (r * r))).filter
        (fun p => F' p.1 p.2 = true)).card : ℝ))
    (hB : GoodApprox (2 * d ^ 2) F' (ValidSet (r * r)) (0.01 * (2 : ℝ) ^ (-(d : ℝ)))) :
    ∃ (s : GadgetStructure (gadgetLength (r * r)) (r * r))
      (R : GadgetRectangle (gadgetLength (r * r)) (r * r)) (k : ℝ),
      IterInv r d F' 0 (zeroOne (r * r)) s R k := by sorry

end WatsonPseudodeterminism.MASeparation.LB
