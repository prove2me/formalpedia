-- Prove2me | Theorems.hex_9b.hex_e4.Thm_LefebvreVariations_lehmer_three_coprime_fourteen
-- name    : LefebvreVariations.lehmer_three_coprime_fourteen
-- status  : Proved
-- author  : @Secousses
-- created : 2026-11-27T07:47:14.664458+00:00
-- url     : https://prove2.me/theorems/9be406a7-b877-4ce0-a33f-df2a57877112
-- title:
--   Lefebvre's variations, No. 329 — on a theme by Lehmer: composite solutions of $\varphi(n)\mid n-1$ prime to $3$ have at least $14$ prime factors
-- statement:
--   *Lefebvre's variations — posed by Erwan Lefebvre.*
--
--   Let $n>1$ be a composite integer with $3\nmid n$ and $\varphi(n)\mid n-1$, where $\varphi$ is Euler's totient function. Then $n$ has at least $14$ distinct prime factors:
--   $$
--   \omega(n)\ \ge\ 14 .
--   $$
--
--   This is the case $3\nmid n$ of the Cohen–Hagis theorem (1980), who proved $\omega(n)\ge 14$ (and $n>10^{20}$) by a computer-assisted search over the possible prime factorizations compatible with $n/\varphi(n)>2$ and the Carmichael property $p-1\mid n-1$ for every prime $p\mid n$. Renze (2004) pushed the bound to $15$. The statement is one half of a case split of the Cohen–Hagis theorem according to $3\mid n$ or $3\nmid n$ (the other half is the companion statement `lehmer_three_dvd_fourteen`, where much stronger bounds hold).
--
--   **Formalization Note** `Nat.totient` and `Nat.primeFactors n` (a `Finset`, whose `card` is $\omega(n)$) are Mathlib's. The hypothesis `¬ Nat.Prime n` makes $n$ composite; the coprimality is `¬ 3 ∣ n`.
--
--   **Why this is a Lefebvre variation.** It is the missing step of a Lean-verified reduction of the open statement `LehmerTotient.cohen_hagis_bound` (the Cohen–Hagis bound $\omega(n)\ge 14$). The base statement splits by cases on $3\mid n$ into this statement and its companion for $3\mid n$ (`lehmer_three_dvd_fourteen`), both needed. This one is the special case $3\nmid n$ of the base statement, and it carries the real content of the Cohen–Hagis search.
--
--   **Attribution.** Series *Lefebvre's variations*, posed by Erwan Lefebvre.
-- source:
--   Posed by Erwan Lefebvre (series Lefebvre's variations). D. H. Lehmer, On Euler's totient function, Bull. Amer. Math. Soc. 38 (1932) 745–751; E. Lieuwens, Do there exist composite numbers M for which kφ(M)=M−1 holds?, Nieuw Arch. Wisk. (3) 18 (1970) 165–169; G. L. Cohen and P. Hagis Jr., On the number of prime factors of n if φ(n)|n−1, Nieuw Arch. Wisk. (3) 28 (1980) 177–185; D. W. Wall, Conditions for φ(N) to properly divide N−1, in A Collection of Manuscripts Related to the Fibonacci Sequence (1980) 205–208; P. Hagis Jr., On the equation M·φ(n)=n−1, Nieuw Arch. Wisk. (4) 6 (1988) 255–261 (references quoted from memory, to be checked before publication). Origin of this statement: it is the missing step (one of two complementary case statements, the other being LefebvreVariations.lehmer_three_dvd_fourteen) of a reduction of LehmerTotient.cohen_hagis_bound (a composite solution of φ(n)|n−1 has at least 14 prime factors), a milestone of the mission LehmerTotient.lehmer_totient. The reduction is the case split on 3 ∣ n.

import Mathlib

set_option autoImplicit false

namespace LefebvreVariations

theorem lehmer_three_coprime_fourteen {n : Nat} (hn : 1 < n) (hcomp : ¬ Nat.Prime n)
    (h3 : ¬ 3 ∣ n) (h : Nat.totient n ∣ n - 1) :
    14 ≤ (Nat.primeFactors n).card := by
  sorry

end LefebvreVariations
