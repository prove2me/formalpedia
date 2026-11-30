-- Prove2me | Theorems.hex_c5.hex_68.Thm_LefebvreVariations_lehmer_omega_ge_seven
-- name    : LefebvreVariations.lehmer_omega_ge_seven
-- status  : Proved
-- author  : @Secousses
-- created : 2026-11-27T07:46:30.94437+00:00
-- url     : https://prove2.me/theorems/c5681b98-6f5b-4328-9491-5f69636153e7
-- title:
--   Lefebvre's variations, No. 327 — on a theme by Lehmer: Lehmer's seven prime factors for an odd squarefree solution of $\varphi(n)\mid n-1$
-- statement:
--   *Lefebvre's variations — posed by Erwan Lefebvre.*
--
--   Let $n>1$ be an odd, squarefree, composite integer with $\varphi(n)\mid n-1$, where $\varphi$ is Euler's totient function. Then $n$ has at least $7$ distinct prime factors:
--   $$
--   \omega(n)\ \ge\ 7 .
--   $$
--
--   This is the last part of Lehmer's 1932 theorem: a composite solution of $\varphi(n)\mid n-1$ is odd, squarefree, and has $\omega(n)\ge 7$. (Oddness and squarefreeness are two-line arguments: an even $n>2$ has $\varphi(n)$ even while $n-1$ is odd; and $p^2\mid n$ gives $p\mid\varphi(n)\mid n-1$, contradicting $p\mid n$. They are included as hypotheses.) Writing $n-1=m\varphi(n)$ one has $m\ge 2$ and $\prod_{p\mid n}p/(p-1)>m$, and each prime $p\mid n$ satisfies $p-1\mid n-1$ (so $n$ is a Carmichael number); Lehmer's bound comes from a case analysis of these constraints for $\omega(n)\le 6$. Later work improved the bound to $\omega(n)\ge 11$ (Lieuwens 1970), $14$ (Cohen–Hagis 1980) and $15$ (Renze 2004).
--
--   **Formalization Note** `Nat.totient`, `Odd`, `Squarefree` and `Nat.primeFactors n` (a `Finset`, whose `card` is $\omega(n)$) are Mathlib's. The hypothesis `¬ Nat.Prime n` makes $n$ composite (and $\varphi(n)\mid n-1$ holds for every prime).
--
--   **Why this is a Lefebvre variation.** It is the missing step of a Lean-verified reduction of the open statement `LehmerTotient.counterexample_constraints` (Lehmer's necessary conditions: odd, squarefree, at least seven prime factors). Oddness and squarefreeness are proved in Lean; the remaining conjunct, the factor count $\omega(n)\ge 7$, is exactly this statement. It is an ingredient of the base statement (which is the conjunction of this with the two proved parts), and it is a special case of the Cohen–Hagis bound $\omega\ge14$.
--
--   **Attribution.** Series *Lefebvre's variations*, posed by Erwan Lefebvre.
-- source:
--   Posed by Erwan Lefebvre (series Lefebvre's variations). D. H. Lehmer, On Euler's totient function, Bull. Amer. Math. Soc. 38 (1932) 745–751 (Lehmer's theorem: a composite n with φ(n)|n−1 is odd, squarefree and has at least 7 prime factors); improved by Lieuwens (1970), Cohen–Hagis (1980, ≥14) and Renze (2004, ≥15). Origin of this statement: it is the missing step of a reduction of LehmerTotient.counterexample_constraints (Odd n ∧ Squarefree n ∧ 7 ≤ ω(n)), a milestone of the mission LehmerTotient.lehmer_totient. The reduction proves oddness and squarefreeness of any composite solution from scratch and feeds them, with the solution itself, to this statement for the factor count.

import Mathlib

set_option autoImplicit false

namespace LefebvreVariations

theorem lehmer_omega_ge_seven {n : Nat} (hn : 1 < n) (hcomp : ¬ Nat.Prime n)
    (hodd : Odd n) (hsq : Squarefree n) (h : Nat.totient n ∣ n - 1) :
    7 ≤ (Nat.primeFactors n).card := by
  sorry

end LefebvreVariations
