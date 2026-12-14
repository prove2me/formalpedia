-- Prove2me | Theorems.hex_5e.hex_b9.Thm_WalkingCat_q54_parameters
-- name    : WalkingCat.q54_parameters
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T10:08:33.614099+00:00
-- url     : https://prove2.me/theorems/5eb9ae58-35e6-5113-9c03-a9ce868272cc
-- title:
--   Q54 is a $[[54,2,10]]$ code
-- statement:
--   Let Q54 be the generalized bicycle code with $\ell=27$, $m=1$,
--   $$A=x^{8}+x^{13}+x^{15}+x^{16},\qquad B=x^{7}+x^{8}+x^{10}+x^{15},$$
--   $x=S_{27}$ the cyclic shift, $H_X=[A\mid B]$ and $H_Z=[B^{\mathsf T}\mid A^{\mathsf T}]$ over $\mathbb F_2$. Then Q54 is a $[[54,2,10]]$ code:
--
--   1. it has $n=2\ell m=54$ physical qubits;
--   2. it encodes $k=n-\operatorname{rank}H_X-\operatorname{rank}H_Z=2$ logical qubits;
--   3. its minimum distance is exactly $10$: some nontrivial $X$- or $Z$-logical operator has weight $10$, and every nontrivial $X$- or $Z$-logical operator has weight at least $10$.
--
--   Q54 hosts the CH2 magic factory, which prepares and verifies two logical H states at a time.
--
--   Differences from the source:
--   - encoding: minimum distance = least weight of a Pauli commuting with all stabilizers and not a stabilizer (App. B) → least weight of a nontrivial $X$-type or $Z$-type logical, $\min(d_X,d_Z)$; reason: for a CSS code a nontrivial logical $X^aZ^b$ has a nontrivial $X$- or $Z$-part of weight at most its own, so the two minima coincide.
--   - encoding: $k=n-\operatorname{rank}(S)$ → $\operatorname{rank}H_X+\operatorname{rank}H_Z+k=n$; reason: the stabilizer matrix of a CSS code has rank $\operatorname{rank}H_X+\operatorname{rank}H_Z$; additive form avoids truncated subtraction.
-- source:
--   arXiv:2604.19481v1, Introduction p. 5 and Table XXX p. 104 (Q54)

import Mathlib
import Definitions.hex_85.hex_b1.Def_BBCode_Setting
import Definitions.hex_00.hex_07.Def_WalkingCat_Codes

namespace WalkingCat

/-- The code Q54 of arXiv:2604.19481v1 (Introduction p. 5, Table XXX p. 104) is a
`[[54, 2, 10]]` code: `n = 54`, `k = 2`, and its minimum distance is exactly `10`. -/
theorem q54_parameters : HasParameters q54A q54B 54 2 10 := by sorry

end WalkingCat
