-- Prove2me | Theorems.hex_a4.hex_88.Thm_NoLowDegTest_fact_2_7
-- name    : NoLowDegTest.fact_2_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:44:10.761068+00:00
-- url     : https://prove2.me/theorems/a4885566-dca6-5ccd-a322-227f2b76bcac
-- title:
--   Fact 2.7 — $\rho^t_V=\mathcal Z^t_V(|+\rangle\langle+|^{\otimes t})$
-- statement:
--   Let $q$ be prime, $V\subseteq\mathbb F_q^n$ a linear code and $t\in\mathbb N$. Then the average codeword state equals the code dephasing channel applied to $t$ copies of $|+\rangle$: $\rho^t_V=\mathcal Z^t_V(|+\rangle\langle+|^{\otimes t})$.
--
--   Differences from the source:
--   - encoding: [n] and F_q^n → a finite index type ι and F_q^ι (n = |ι|; the empty index type is admitted, where the statement holds trivially); reason: same objects with n = |ι|
-- source:
--   Alrabiah, Arunachalam, Grewal and Wright, arXiv:2608.00265v1, Fact 2.7, p. 9

import Mathlib
import Definitions.hex_97.hex_e8.Def_NoLowDegTest_Basic

set_option autoImplicit false

open Matrix ComplexOrder

namespace NoLowDegTest

/-- Fact 2.7, arXiv:2608.00265v1, p. 9 (average codeword as channel output):
`ρ^t_V = Z^t_V(|+⟩⟨+|^{⊗t})`. -/
theorem fact_2_7 {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [Fact q.Prime]
    (V : Submodule (ZMod q) (ι → ZMod q)) (t : ℕ) :
    rho V t = dephase V t (proj (tensorPow (plusState ι) t)) := by sorry

end NoLowDegTest
