-- Prove2me | Theorems.hex_d8.hex_21.Thm_WalkingCat_q70_parameters
-- name    : WalkingCat.q70_parameters
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T10:08:31.457695+00:00
-- url     : https://prove2.me/theorems/d8211648-7e24-524e-9b8e-474c3198dd91
-- title:
--   Q70 is a $[[70,6,9]]$ code
-- statement:
--   Let Q70 be the bivariate bicycle code with $\ell=7$, $m=5$,
--   $$A=y^{2}+x^{2}+x^{3}+x^{4},\qquad B=y+x+x^{3},$$
--   $x=S_7\otimes I_5$, $y=I_7\otimes S_5$ ($S_\ell$ the $\ell\times\ell$ cyclic shift), $H_X=[A\mid B]$ and $H_Z=[B^{\mathsf T}\mid A^{\mathsf T}]$ over $\mathbb F_2$. Then Q70 is a $[[70,6,9]]$ code:
--
--   1. it has $n=2\ell m=70$ physical qubits;
--   2. it encodes $k=n-\operatorname{rank}H_X-\operatorname{rank}H_Z=6$ logical qubits;
--   3. its minimum distance is exactly $9$: some nontrivial $X$- or $Z$-logical operator has weight $9$, and every nontrivial $X$- or $Z$-logical operator has weight at least $9$.
--
--   Q70 is the code of the single-code and fast instances of the architecture: it stores six logical qubits as a memory, supports frame tracking of every 6-qubit logical Clifford gate, and hosts the MEK magic-state distillation scheme.
--
--   Differences from the source:
--   - encoding: minimum distance = least weight of a Pauli commuting with all stabilizers and not a stabilizer (App. B) → least weight of a nontrivial $X$-type or $Z$-type logical, $\min(d_X,d_Z)$; reason: for a CSS code a nontrivial logical $X^aZ^b$ has a nontrivial $X$- or $Z$-part of weight at most its own, so the two minima coincide.
--   - encoding: $k=n-\operatorname{rank}(S)$ → $\operatorname{rank}H_X+\operatorname{rank}H_Z+k=n$; reason: the stabilizer matrix of a CSS code has rank $\operatorname{rank}H_X+\operatorname{rank}H_Z$; additive form avoids truncated subtraction.
-- source:
--   arXiv:2604.19481v1, Introduction p. 5 and Table XXX p. 104 (Q70); abstract p. 1

import Mathlib
import Definitions.hex_85.hex_b1.Def_BBCode_Setting
import Definitions.hex_00.hex_07.Def_WalkingCat_Codes

namespace WalkingCat

/-- The code Q70 of arXiv:2604.19481v1 (Introduction p. 5, Table XXX p. 104) is a
`[[70, 6, 9]]` code: `n = 70`, `k = 6`, and its minimum distance is exactly `9`. -/
theorem q70_parameters : HasParameters q70A q70B 70 6 9 := by sorry

end WalkingCat
