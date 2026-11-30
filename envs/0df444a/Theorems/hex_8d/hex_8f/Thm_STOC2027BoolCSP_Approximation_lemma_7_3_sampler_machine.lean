-- Prove2me | Theorems.hex_8d.hex_8f.Thm_STOC2027BoolCSP_Approximation_lemma_7_3_sampler_machine
-- name    : STOC2027BoolCSP.Approximation.lemma_7_3_sampler_machine
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:55:45.352181+00:00
-- url     : https://prove2.me/theorems/8d8f3898-d6d1-416c-a8fc-908b0ae1ba68
-- title:
--   Lemma 7.3 (computation): a machine computing the sampler $\widetilde Z_b$
-- statement:
--   There are one finite bit machine and one polynomial $P$ such that for every integer $b\ge2$ and every string $s$ of $b$ unbiased bits, the machine, run on the unary code of $b$ with random tape $s$, halts within $P(b)$ steps with the code of the rational sampler output $\widetilde Z_b(s)$ of Lemma 7.3 on its output stack.
--
--   This is the computational assertion of Lemma 7.3: the sampler uses exactly $b$ random bits and polynomially many bit operations in $b$. The sampler (definition `STOC2027BoolCSP_Approximation_Sampler`) needs only exact integer and dyadic arithmetic: $2b+3$ bisection steps, each comparing two truncated Taylor sums of degree polynomial in $b$.
-- source:
--   Zheng, He, Xie, Approximation and Even Arity Hardness for Boolean Constraint Satisfaction, STOC 2027 submission #40, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/40.pdf, Section 7.3, Lemma 7.3 and its proof, printed pp. 15-16

import Mathlib
import Definitions.hex_2a.hex_39.Def_STOC2027BoolCSP_Approximation_Encoding
import Definitions.hex_65.hex_bf.Def_STOC2027BoolCSP_Approximation_Machine
import Definitions.hex_82.hex_92.Def_STOC2027BoolCSP_Approximation_Sampler

namespace STOC2027BoolCSP.Approximation

/-- Lemma 7.3, computational part (printed pp. 15–16): one fixed machine, on input `b ≥ 2` in unary
and a random tape of exactly `b` unbiased bits `s`, halts within a fixed polynomial in `b` steps
with the code of the explicit sampler output `sampleOut b s` (certified bisection for the normal
quantile at `(J + 1/2) 2^{-b}` with a certified Taylor evaluation of the normal integral). -/
theorem lemma_7_3_sampler_machine :
    ∃ (Mach : CoinMachine) (P : Polynomial ℕ), ∀ b : ℕ, 2 ≤ b → ∀ s : Fin b → Bool,
      Mach.HaltsWithin (unaryCode b) (List.ofFn s) (P.eval b) (ratCode (Sampler.sampleOut b s)) := by
  sorry

end STOC2027BoolCSP.Approximation
