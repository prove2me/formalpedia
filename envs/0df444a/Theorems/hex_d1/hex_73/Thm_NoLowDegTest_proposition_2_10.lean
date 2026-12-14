-- Prove2me | Theorems.hex_d1.hex_73.Thm_NoLowDegTest_proposition_2_10
-- name    : NoLowDegTest.proposition_2_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:44:12.776999+00:00
-- url     : https://prove2.me/theorems/d173177a-8aa1-5422-893d-ae01d97816b7
-- title:
--   Proposition 2.10 — $\|\Pi^V_s|+\rangle^{\otimes t}\|_2^2=\Pr[Me_t=s]$
-- statement:
--   Let $q$ be prime, $M\in\mathbb F_q^{\ell\times n}$ (a generator matrix of a linear code $V$, namely its row space) and $s\in\mathbb F_q^\ell$. Then $\|\Pi^V_s|+\rangle^{\otimes t}\|_2^2=\Pr[Me_t=s]$, where $e_t\sim\mathcal E^t_{n,q}$.
--
--   Differences from the source:
--   - encoding: [n] and F_q^n → a finite index type ι and F_q^ι (n = |ι|; the empty index type is admitted, where the statement holds trivially); reason: same objects with n = |ι|
--   - encoding: a linear code V with generator matrix M → the matrix M alone (Π^V_s depends only on M); reason: every M is a generator matrix of its row space, so the same instances
-- source:
--   Alrabiah, Arunachalam, Grewal and Wright, arXiv:2608.00265v1, Proposition 2.10, p. 10

import Mathlib
import Definitions.hex_97.hex_e8.Def_NoLowDegTest_Basic

set_option autoImplicit false

open Matrix ComplexOrder

namespace NoLowDegTest

/-- Proposition 2.10, arXiv:2608.00265v1, p. 10 (outcome probabilities): for a matrix
`M ∈ F_q^{ℓ×n}` (a generator matrix of its row space `V`) and `s ∈ F_q^ℓ`,
`‖Π^V_s |+⟩^{⊗t}‖₂² = Pr[M e_t = s]`, `e_t ∼ E^t_{n,q}`. -/
theorem proposition_2_10 {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [Fact q.Prime]
    (ℓ : ℕ) (M : Matrix (Fin ℓ) ι (ZMod q)) (t : ℕ) (s : Fin ℓ → ZMod q) :
    ∑ a, ‖(synProj M t s *ᵥ tensorPow (plusState ι) t) a‖ ^ 2 = synProb M t s := by sorry

end NoLowDegTest
