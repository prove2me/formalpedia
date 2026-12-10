-- Prove2me | Theorems.hex_c9.hex_0c.Thm_GRHLean_exists_entireL_quadTwist_ne_zero
-- name    : GRHLean.exists_entireL_quadTwist_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-10T07:52:25.684066+00:00
-- url     : https://prove2.me/theorems/c90c58ac-80d4-564b-8707-3a3b84be87d4
-- title:
--   Some prime in a unit class has quadratic twists with no zeros in a given box (GRHLean)
-- statement:
--   Let $N \ge 1$, let $a$ be a unit mod $N$, let $\beta > 1/2$ and $y \in \mathbb R$. Suppose every prime $d \equiv a \pmod N$ satisfies $d \equiv 7 \pmod 8$ and $\gcd(N, d) = 1$. Then there is a prime $d \equiv a \pmod N$ such that for every Dirichlet character $\xi$ mod $N$ and every $s$ with $\operatorname{Re} s \ge \beta$ and $|\operatorname{Im} s| \le y$,
--   $$\tilde L\bigl(s, \xi \cdot (\tfrac{\cdot}{d})\bigr) \ne 0,$$
--   where $\xi\cdot(\tfrac{\cdot}{d})$ is the twist of $\xi$ by the Legendre symbol mod $d$ (`GRHLean.quadTwist`) and $\tilde L$ is `GRHLean.entireL`.
--
--   The proof is a zero-density estimate for quadratic twists (Jutila, *On mean values of Dirichlet polynomials with real characters*, Acta Arith. 27 (1975)): a three-lines bound at a zero, a mean-square bound for Jacobi-symbol theta sums via the Pólya–Vinogradov inequality, and the divergence of $\sum 1/p$ over primes in the class.
-- source:
--   Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions, https://github.com/lsernau/grh-lean (commit 72fead1, folder grh-compact/src; Apache-2.0); ported to Lean 4.33.1 and Mathlib 0df444a3 and every declaration moved under the namespace GRHLean. The proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf); https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean#L193, lemma exists_entireL_quadTwist_ne_zero

import Mathlib
import Definitions.hex_22.hex_43.Def_GRHLeanT001
import Definitions.hex_37.hex_75.Def_GRHLeanT002

-- from GRHLean.Lib.Analytic.QuadraticTwist.ZeroFreeTwist
attribute [-instance] IdemSemiring.toCanonicallyOrderedAdd IdemSemiring.toMulLeftMono

section
-- module Lib.Analytic.QuadraticTwist.ZeroFreeTwist
attribute [-instance] _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Known result: Zero density for quadratic twists by mean values over real characters. This file
only finds one prime in a given class whose quadratic twists have no zero up to a given height right
of a line beyond the critical line. The proof uses a three-lines argument and a smoothed mean square
of Jacobi symbol sums. Source: Jutila, On mean values of Dirichlet polynomials with real characters,
Acta Arith. 27 (1975) 191-198.

This file: Some prime in a class has quadratic twists zero-free on a half-strip; three lines. -/
seal Finset.univ Finset.sum Finset.prod

open _root_.ArithmeticFunction _root_.DirichletCharacter _root_.Complex _root_.ArithmeticFunction.Moebius _root_.GRHLean.Finset _root_.Finset _root_.Real _root_.ZMod _root_.ArithmeticFunction.vonMangoldt _root_.LSeries _root_.DirichletCharacter.LSeries _root_.Filter _root_.jacobiSym _root_.legendreSym _root_.jacobiSym.legendreSym _root_.MeasureTheory _root_.Nat _root_.Finset.Nat _root_.Filter.Nat _root_.NumberTheorySymbols

variable {N : ℕ} [NeZero N] (ξ : DirichletCharacter ℂ N) (j : Fin 2) {η : ℝ}

/-- Let β > 1/2, y real, and a a unit mod N whose primes are ≡ 7 mod 8 and prime to N. For some
prime d ≡ a, no L̃(s, ξ·(·/d)), ξ mod N, vanishes on re s ≥ β, |im s| ≤ y; L̃ is `entireL`.

Known result: Zero density for quadratic twists by mean values over real characters. -/
lemma exists_entireL_quadTwist_ne_zero {β} y {a : ZMod N} (hβ : 1 / 2 < β) (ha : IsUnit a) (H :
  ∀ d : Primes, d = a → d.1 % 8 = 7 ∧ N.Coprime d) : ∃ d : Primes, d = a ∧ ∀ ξ s,
  β ≤ re s → |im s| ≤ y → entireL (@quadTwist
  N ξ d _) s ≠ 0 := by
  sorry

end GRHLean
end
