-- Prove2me | Theorems.hex_63.hex_b7.Thm_CentralStrQ_Supplement_lemma_4_39
-- name    : CentralStrQ.Supplement.lemma_4_39
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:39:29.300879+00:00
-- url     : https://prove2.me/theorems/63b759d4-3270-5fbc-b460-3057b6a4ec49
-- title:
--   Lemma 4.39 — nonperiodic occurrences via the synchronizing set
-- statement:
--   Let $T\in\Sigma^n$ with $n\ge2$, let $\tau\in[1\,.\,.\,\lfloor n/2\rfloor]$, and let $\mathsf S$ be a $\tau$-synchronizing set of $T$ (Definition 3.40): $\mathsf S\subseteq[1\,.\,.\,n-2\tau+1]$, membership of a position in $\mathsf S$ depends only on the length-$2\tau$ factor starting there (consistency), and for every $i\in[1\,.\,.\,n-3\tau+2]$ the window $[i\,.\,.\,i+\tau)$ avoids $\mathsf S$ exactly when $i\in\mathsf R(\tau,T)$, the set of positions $i$ with $\mathrm{per}(T[i\,.\,.\,i+3\tau-1))\le\tau/3$ (density). For $j\in[1\,.\,.\,n-3\tau+2]\setminus\mathsf R(\tau,T)$, the distinguishing prefix of the suffix at $j$ is $\mathrm{DistPrefix}(j,\tau,T,\mathsf S)=T[j\,.\,.\,\mathrm{succ}_{\mathsf S}(j)+2\tau)$, where $\mathrm{succ}_{\mathsf S}(j)=\min\{s\in\mathsf S: s\ge j\}$, and $\mathcal D(\tau,T,\mathsf S)$ is the set of all these strings (Definition 4.33). A pattern $P\in\Sigma^m$ is $\tau$-nonperiodic unless $m\ge3\tau-1$ and $\mathrm{per}(P[1\,.\,.\,3\tau-1])\le\tau/3$ (Definition 3.39), and $T^\infty$ is the infinite power of $T$, $T^\infty[i]=T[1+(i-1)\bmod n]$ for $i\in\mathbb Z$.
--
--   Let $m\ge1$, let $D\in\mathcal D(\tau,T,\mathsf S)$, and let $P\in\Sigma^m$ be a $\tau$-nonperiodic pattern such that no nonempty suffix of $T$ is a proper prefix of $P$, and $D$ is a prefix of $P$. Put $\delta_{\mathrm{text}}=|D|-2\tau$ and write $P=AB$ with $|A|=\delta_{\mathrm{text}}$. Then
--   $$\mathrm{Occ}(P,T)=\{\,s-\delta_{\mathrm{text}} : s\in\mathsf S,\ A\text{ is a suffix of }T^\infty[s-m\,.\,.\,s),\ B\text{ is a prefix of }T^\infty[s\,.\,.\,s+m)\,\}.$$
--
--   Thus the occurrences of $P$ are exactly the synchronizing positions whose left context ends with $A$ and whose right context starts with $B$, shifted by $\delta_{\mathrm{text}}$; this reduces pattern matching for nonperiodic patterns to queries on the contexts of the synchronizing positions.
--
--   **Formalization Note** Strings are lists of natural numbers with 1-based positions; $T^\infty[a\,.\,.\,b)$ is the published `infFactor`. Both sides are compared as sets of integers, with $\mathrm{Occ}(P,T)=\{x\in[1\,.\,.\,n]: x+m\le n+1,\ T[x\,.\,.\,x+m)=P\}$.
-- source:
--   Kempa–Kociumaka, A Complete Characterization of Central String Queries in Compact Space, STOC 2027 submission (manuscript sha256 dea2f74f…c96f346), Lemma 4.39, p.32 (PDF p.33), citing [KK26c]

import Mathlib
import Definitions.hex_b3.hex_c8.Def_CentralStrQ_Strings
import Definitions.hex_a5.hex_c0.Def_CentralStrQ_SyncSet
import Definitions.hex_eb.hex_54.Def_ConstTimeISA_Main_Prefix
import Definitions.hex_76.hex_46.Def_CentralStrQ_Supp7_SyncStrings

set_option autoImplicit false

namespace CentralStrQ.Supplement

open CentralStrQ ConstTimeISA.Main

/-- Kempa–Kociumaka, *A Complete Characterization of Central String Queries in Compact Space*, STOC 2027 submission (manuscript sha256 dea2f74f…c96f346), Lemma 4.39, p.32 (PDF p.33), citing [KK26c]: "Let n ∈ ℤ≥2, m ∈ ℤ≥1, T ∈ Σⁿ, τ ∈ [1..⌊n/2⌋], and let S be a τ-synchronizing set of T. Let D ∈ D(τ, T, S) (Definition 4.33), and let P ∈ Σᵐ be a τ-nonperiodic pattern (Definition 3.39) such that no nonempty suffix of T is a proper prefix of P, and D is a prefix of P. Denote δ_text = |D| − 2τ, and let A and B be such that P = AB and |A| = δ_text. Then, it holds Occ(P, T) = {s − δ_text : s ∈ S, A is a suffix of T^∞[s − m..s), and B is a prefix of T^∞[s..s + m)}."

**Formalization Note.** Strings are `List ℕ` (integer alphabet). `T^∞[a..b)` is the published `infFactor T a b` (integer indices). Both sides are sets of integers: `Occ(P, T)` (Definition 3.1) is `{x : x ∈ [1..n], x + m ≤ n + 1, T[x..x+m) = P}` and the right-hand side may a priori contain nonpositive integers. `A = P[1..δ]` and `B = P(δ..m]` (`take`/`drop`). "A nonempty suffix of T is a proper prefix of P" is `T[j..n] <+: P` with `|T[j..n]| < m` for some `j ∈ [1..n]`. Strings are lists with 1-based positions (`T[j]` is entry `j − 1`), `n = |T|`; `factor T i j = T[i..j)`, `suffix T j = T[j..n]`. `IsSyncSet τ T S` is the published τ-synchronizing set predicate (Definition 3.40; it includes the standing assumptions `n ≥ 2` and `τ ∈ [1..⌊n/2⌋]`), `R(τ, T)` is `periodicPositions τ T` (Definition 3.38), `per` is the smallest period, and `D(τ, T, S)`, `succ_S` are the published `distPrefixes`, `succSet` (definition `CentralStrQ_Supp7_SyncStrings`, Definitions 4.32 and 4.33). “P is τ-nonperiodic” (Definition 3.39) is the negation of `3τ − 1 ≤ |P| ∧ 3·per(P[1..3τ−1]) ≤ τ`. -/
theorem lemma_4_39 (T : List ℕ) (τ : ℕ) (S : Finset ℕ) (hS : IsSyncSet τ T S)
    (D : List ℕ) (hD : D ∈ distPrefixes τ T S) (P : List ℕ) (hm1 : 1 ≤ P.length)
    (hnp : ¬ (3 * τ - 1 ≤ P.length ∧ 3 * per (P.take (3 * τ - 1)) ≤ τ))
    (hsuf : ∀ j ∈ Finset.Icc 1 T.length, ¬ (suffix T j <+: P ∧ (suffix T j).length < P.length))
    (hDP : D <+: P) :
    let δ := D.length - 2 * τ
    let A := P.take δ
    let B := P.drop δ
    {x : ℤ | 1 ≤ x ∧ x ≤ T.length ∧ x + P.length ≤ T.length + 1 ∧
        factor T x.toNat (x.toNat + P.length) = P} =
      {x : ℤ | ∃ s ∈ S, x = (s : ℤ) - δ ∧ A <:+ infFactor T ((s : ℤ) - P.length) s ∧
        B <+: infFactor T s ((s : ℤ) + P.length)} := by sorry

end CentralStrQ.Supplement
