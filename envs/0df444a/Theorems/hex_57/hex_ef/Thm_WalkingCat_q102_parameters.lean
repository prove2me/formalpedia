-- Prove2me | Theorems.hex_57.hex_ef.Thm_WalkingCat_q102_parameters
-- name    : WalkingCat.q102_parameters
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T10:08:36.266484+00:00
-- url     : https://prove2.me/theorems/57ef45c3-611e-5a34-9c82-a904573077bd
-- title:
--   Q102 is a $[[102,22,9]]$ code
-- statement:
--   Let Q102 be the generalized bicycle code with $\ell=51$, $m=1$,
--   $$A=x^{22}+x^{26}+x^{37}+x^{50},\qquad B=x^{19}+x^{28}+x^{29}+x^{35},$$
--   $x=S_{51}$ the cyclic shift, $H_X=[A\mid B]$ and $H_Z=[B^{\mathsf T}\mid A^{\mathsf T}]$ over $\mathbb F_2$. Then Q102 is a $[[102,22,9]]$ code:
--
--   1. it has $n=2\ell m=102$ physical qubits;
--   2. it encodes $k=n-\operatorname{rank}H_X-\operatorname{rank}H_Z=22$ logical qubits;
--   3. its minimum distance is exactly $9$: some nontrivial $X$- or $Z$-logical operator has weight $9$, and every nontrivial $X$- or $Z$-logical operator has weight at least $9$.
--
--   Q102 is the memory code of the dense walking cat architecture, encoding 22 logical qubits per memory block.
--
--   Differences from the source:
--   - encoding: minimum distance = least weight of a Pauli commuting with all stabilizers and not a stabilizer (App. B) → least weight of a nontrivial $X$-type or $Z$-type logical, $\min(d_X,d_Z)$; reason: for a CSS code a nontrivial logical $X^aZ^b$ has a nontrivial $X$- or $Z$-part of weight at most its own, so the two minima coincide.
--   - encoding: $k=n-\operatorname{rank}(S)$ → $\operatorname{rank}H_X+\operatorname{rank}H_Z+k=n$; reason: the stabilizer matrix of a CSS code has rank $\operatorname{rank}H_X+\operatorname{rank}H_Z$; additive form avoids truncated subtraction.
-- source:
--   arXiv:2604.19481v1, Introduction p. 5 and Table XXX p. 104 (Q102); abstract p. 1

import Mathlib
import Definitions.hex_85.hex_b1.Def_BBCode_Setting
import Definitions.hex_00.hex_07.Def_WalkingCat_Codes

namespace WalkingCat

/-- The code Q102 of arXiv:2604.19481v1 (Introduction p. 5, Table XXX p. 104) is a
`[[102, 22, 9]]` code: `n = 102`, `k = 22`, and its minimum distance is exactly `9`. -/
theorem q102_parameters : HasParameters q102A q102B 102 22 9 := by sorry

end WalkingCat
