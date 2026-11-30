-- Prove2me | Theorems.hex_75.hex_1e.Thm_CentralStrQ_Supplement_lemma_10_3
-- name    : CentralStrQ.Supplement.lemma_10_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:41:44.562571+00:00
-- url     : https://prove2.me/theorems/751e02a1-98d6-5861-885f-75f46084324d
-- title:
--   Lemma 10.3 — Dictionary Matching via PLCP of a binary codeword encoding
-- statement:
--   Let $n,m,k\in\mathbb Z_{\ge1}$, let $T\in\{0,1\}^n$ be a binary text, and let $\mathcal D=\{P_1,\dots,P_k\}\subseteq\{0,1\}^m$ be a set of $k$ pairwise distinct binary patterns of length $m$. For $a\in[0\,.\,.\,4)$ define the length-eight codeword
--
--   $$C_a:=01110\cdot\mathrm{bin}_2(a)\cdot 0,$$
--
--   where $\mathrm{bin}_2(a)$ is the two-bit binary representation of $a$; thus $C_0\prec C_1\prec C_2\prec C_3$. For a binary string $X$ let $C(X):=C_{X[1]+1}\,C_{X[2]+1}\cdots C_{X[|X|]+1}$ (the symbols $0,1$ are encoded by $C_1,C_2$), and set
--
--   $$U:=C(T)\cdot C_0\cdot\bigodot_{h=1}^{k}\bigl(C(P_h)\cdot C_3\bigr).$$
--
--   Then:
--
--   1. $|U|=8\,(n+1+k(m+1))$;
--   2. for every $i\in[1\,.\,.\,k]$, with $r_i:=8\,(n+1+(i-1)(m+1))+1$ the starting position of $C(P_i)$ in $U$,
--   $$\mathrm{Occ}(P_i,T)\neq\emptyset\iff\mathrm{PLCP}_U[r_i]\ge 8m.$$
--
--   Here $\mathrm{Occ}(P,T)$ is the set of starting positions of occurrences of $P$ in $T$ (Definition 3.1) and $\mathrm{PLCP}_U[j]$ is the length of the longest common prefix of the suffix $U[j\,.\,.\,|U|]$ and its lexicographic predecessor among the suffixes of $U$, or $0$ if it has none (Definition 3.13).
--
--   This is the binary encoding that reduces Dictionary Matching to PLCP queries: whether some pattern occurs in the text can be read off from $k$ PLCP values of a binary string of length $O(n+km)$. It underlies the conditional lower bounds for PLCP preprocessing (Proposition 10.4, Corollaries 10.5–10.7).
--
--   **Formalization Note** Strings are lists of natural numbers with 1-based positions; binary strings have all symbols below $2$. The patterns form a duplicate-free list `Pats` of length $k$, and $P_i$ is its $i$-th entry. $C_a$ is the list `[0,1,1,1,0, a/2, a%2, 0]`. The condition $\mathrm{Occ}(P_i,T)\ne\emptyset$ is written out as the existence of $x\in[1\,.\,.\,n]$ with $x+m\le n+1$ and $T[x\,.\,.\,x+m)=P_i$; $\mathrm{PLCP}$ is the published PLCP array.
-- source:
--   Kempa–Kociumaka, A Complete Characterization of Central String Queries in Compact Space, STOC 2027 submission (manuscript sha256 dea2f74f66f1bd686c8e3c6d4e11f36643253c3c86a04fc5faa1c3ac1c96f346), Lemma 10.3, pp.182-183 (PDF pp.183-184)

import Mathlib
import Definitions.hex_b3.hex_c8.Def_CentralStrQ_Strings

set_option autoImplicit false

namespace CentralStrQ.Supplement

open CentralStrQ

/-- Kempa–Kociumaka, *A Complete Characterization of Central String Queries in Compact Space*, STOC 2027 submission (manuscript sha256 dea2f74f…c96f346), Lemma 10.3, pp.182–183 (PDF pp.183–184): "Let n, m, k ∈ Z≥1, let T ∈ {0,1}^n, and let D = {P1, …, Pk} ⊆ {0,1}^m be a set of k patterns. For every a ∈ [0..4), let C_a := 01110·bin2(a)·0, where bin2(a) is the length-two binary representation of a. For every X ∈ {0,1}*, denote C(X) := ⨀_{j=1}^{|X|} C_{X[j]+1}. Let U := C(T)·C_0·⨀_{h=1}^{k} (C(P_h)·C_3). Then, |U| = 8(n + 1 + k(m + 1)). For every i ∈ [1..k], let r_i := 8(n + 1 + (i − 1)(m + 1)) + 1. It holds Occ(P_i, T) ≠ ∅ ⟺ PLCP_U[r_i] ≥ 8m (see Definitions 3.1 and 3.13)."

**Formalization Note.** Strings are `List ℕ` with 1-based positions; binary strings have all symbols below `2`. The patterns are the list `Pats = [P₁, …, P_k]`, pairwise distinct (`Nodup`, "a set of k patterns"); `P_i` is `Pats.getD (i - 1) []`. The codeword `C_a` is `[0,1,1,1,0, a / 2, a % 2, 0]`. `Occ(P, T) ≠ ∅` is written out (Definition 3.1): some `x ∈ [1..n]` with `x + |P| ≤ n + 1` and `T[x..x+|P|) = P` (`factor`). `PLCP` is the published PLCP array (Definition 3.13). -/
theorem lemma_10_3 (n m k : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (T : List ℕ) (hT : T.length = n) (hTb : ∀ c ∈ T, c < 2)
    (Pats : List (List ℕ)) (hPk : Pats.length = k)
    (hPm : ∀ P ∈ Pats, P.length = m ∧ ∀ c ∈ P, c < 2) (hPd : Pats.Nodup) :
    let C : ℕ → List ℕ := fun a => [0, 1, 1, 1, 0, a / 2, a % 2, 0]
    let CX : List ℕ → List ℕ := fun X => (X.map fun x => C (x + 1)).flatten
    let U : List ℕ := CX T ++ C 0 ++ (Pats.map fun P => CX P ++ C 3).flatten
    U.length = 8 * (n + 1 + k * (m + 1)) ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ k →
        ((∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ x + m ≤ n + 1 ∧ factor T x (x + m) = Pats.getD (i - 1) []) ↔
          8 * m ≤ PLCP U (8 * (n + 1 + (i - 1) * (m + 1)) + 1)) := by sorry

end CentralStrQ.Supplement
