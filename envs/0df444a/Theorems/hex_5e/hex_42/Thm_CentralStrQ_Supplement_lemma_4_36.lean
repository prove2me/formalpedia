-- Prove2me | Theorems.hex_5e.hex_42.Thm_CentralStrQ_Supplement_lemma_4_36
-- name    : CentralStrQ.Supplement.lemma_4_36
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:39:56.135882+00:00
-- url     : https://prove2.me/theorems/5e421663-968a-5697-b6b8-385d68563348
-- title:
--   Lemma 4.36 — a unique distinguishing prefix of every occurring nonperiodic pattern
-- statement:
--   Let $T\in\Sigma^n$ with $n\ge2$, let $\tau\in[1\,.\,.\,\lfloor n/2\rfloor]$, and let $\mathsf S$ be a $\tau$-synchronizing set of $T$ (Definition 3.40): $\mathsf S\subseteq[1\,.\,.\,n-2\tau+1]$, membership of a position in $\mathsf S$ depends only on the length-$2\tau$ factor starting there (consistency), and for every $i\in[1\,.\,.\,n-3\tau+2]$ the window $[i\,.\,.\,i+\tau)$ avoids $\mathsf S$ exactly when $i\in\mathsf R(\tau,T)$, the set of positions $i$ with $\mathrm{per}(T[i\,.\,.\,i+3\tau-1))\le\tau/3$ (density). For $j\in[1\,.\,.\,n-3\tau+2]\setminus\mathsf R(\tau,T)$, the distinguishing prefix of the suffix at $j$ is $\mathrm{DistPrefix}(j,\tau,T,\mathsf S)=T[j\,.\,.\,\mathrm{succ}_{\mathsf S}(j)+2\tau)$, where $\mathrm{succ}_{\mathsf S}(j)=\min\{s\in\mathsf S: s\ge j\}$, and $\mathcal D(\tau,T,\mathsf S)$ is the set of all these strings (Definition 4.33). A pattern $P\in\Sigma^m$ is $\tau$-periodic if $m\ge3\tau-1$ and $\mathrm{per}(P[1\,.\,.\,3\tau-1])\le\tau/3$, and $\tau$-nonperiodic otherwise (Definition 3.39).
--
--   Let $m\ge1$ and let $P\in\Sigma^m$ be a $\tau$-nonperiodic pattern with $m\ge 3\tau-1$ that occurs in $T$, i.e. $\mathrm{Occ}(P,T)\neq\emptyset$. Then there is exactly one string
--   $$D\in\mathcal D(\tau,T,\mathsf S)\quad\text{that is a prefix of }P.$$
--
--   This is how a nonperiodic pattern is matched to its synchronizing position: its distinguishing prefix determines the offset $\delta=|D|-2\tau$ of the first synchronizing position inside every occurrence. As Remark 4.37 notes, no assumption on the final symbol of $T$ is needed.
--
--   **Formalization Note** The alphabet is any linearly ordered type; $\mathrm{Occ}(P,T)\ne\emptyset$ is written out as the existence of $j\in[1\,.\,.\,n]$ with $j+m\le n+1$ and $T[j\,.\,.\,j+m)=P$.
-- source:
--   Kempa–Kociumaka, A Complete Characterization of Central String Queries in Compact Space, STOC 2027 submission (manuscript sha256 dea2f74f…c96f346), Lemma 4.36, p.32 (PDF p.33), citing [KK23]

import Mathlib
import Definitions.hex_b3.hex_c8.Def_CentralStrQ_Strings
import Definitions.hex_a5.hex_c0.Def_CentralStrQ_SyncSet
import Definitions.hex_eb.hex_54.Def_ConstTimeISA_Main_Prefix
import Definitions.hex_76.hex_46.Def_CentralStrQ_Supp7_SyncStrings

set_option autoImplicit false

namespace CentralStrQ.Supplement

open CentralStrQ ConstTimeISA.Main

/-- Kempa–Kociumaka, *A Complete Characterization of Central String Queries in Compact Space*, STOC 2027 submission (manuscript sha256 dea2f74f…c96f346), Lemma 4.36, p.32 (PDF p.33), citing [KK23]: "Let n ∈ ℤ≥2 and T ∈ Σⁿ. For τ ∈ [1..⌊n/2⌋], let S be a τ-synchronizing set of T (Definition 3.40). Let m ∈ ℤ≥1 and P ∈ Σᵐ be a τ-nonperiodic pattern (Definition 3.39) such that m ≥ 3τ − 1 and Occ(P, T) ≠ ∅. Then, there exists a unique D ∈ D(τ, T, S) (Definition 4.33) that is a prefix of P." Remark 4.37: the lemma applies to arbitrary texts.

**Formalization Note.** The alphabet Σ is any linearly ordered type. `Occ(P, T) ≠ ∅` (Definition 3.1) is written out: some `j ∈ [1..n]` with `j + m ≤ n + 1` and `T[j..j+m) = P`. Strings are lists with 1-based positions (`T[j]` is entry `j − 1`), `n = |T|`; `factor T i j = T[i..j)`, `suffix T j = T[j..n]`. `IsSyncSet τ T S` is the published τ-synchronizing set predicate (Definition 3.40; it includes the standing assumptions `n ≥ 2` and `τ ∈ [1..⌊n/2⌋]`), `R(τ, T)` is `periodicPositions τ T` (Definition 3.38), `per` is the smallest period, and `D(τ, T, S)`, `succ_S` are the published `distPrefixes`, `succSet` (definition `CentralStrQ_Supp7_SyncStrings`, Definitions 4.32 and 4.33). “P is τ-nonperiodic” (Definition 3.39) is the negation of `3τ − 1 ≤ |P| ∧ 3·per(P[1..3τ−1]) ≤ τ`. -/
theorem lemma_4_36 {α : Type} [LinearOrder α] (T : List α) (τ : ℕ) (S : Finset ℕ)
    (hS : IsSyncSet τ T S) (P : List α) (hm1 : 1 ≤ P.length)
    (hnp : ¬ (3 * τ - 1 ≤ P.length ∧ 3 * per (P.take (3 * τ - 1)) ≤ τ))
    (hm : 3 * τ - 1 ≤ P.length)
    (hocc : ∃ j ∈ Finset.Icc 1 T.length, j + P.length ≤ T.length + 1 ∧ factor T j (j + P.length) = P) :
    ∃! D : List α, D ∈ distPrefixes τ T S ∧ D <+: P := by sorry

end CentralStrQ.Supplement
