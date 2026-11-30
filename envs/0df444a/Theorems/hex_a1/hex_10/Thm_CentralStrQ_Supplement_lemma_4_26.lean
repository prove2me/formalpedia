-- Prove2me | Theorems.hex_a1.hex_10.Thm_CentralStrQ_Supplement_lemma_4_26
-- name    : CentralStrQ.Supplement.lemma_4_26
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:23:33.400961+00:00
-- url     : https://prove2.me/theorems/a110154d-27fb-52a8-999d-958e93a64b0a
-- title:
--   Lemma 4.26 — the SA-interval of $\overline{X}\cdot c$ in $\mathrm{seq\text{-}to\text{-}str}_\sigma(W)$
-- statement:
--   Let $\sigma\in\mathbb Z_{\ge2}$ and let $W[1\,.\,.\,m]$ be a sequence of $m\ge\sigma$ strings, each of length exactly $\ell\ge1$, over the alphabet $[0\,.\,.\,\sigma)$. Let
--
--   $$T=\mathrm{seq\text{-}to\text{-}str}_\sigma(W)=\bigodot_{i=1}^{m}\bigl(\overline{W[i]}\cdot c\cdot s(i-1)\bigr)$$
--
--   be the sequence-to-string mapping (Definition 4.25), where $\overline{Y}$ denotes the reversal of $Y$, $c=\sigma$ is a separator, and $s(t)$ is the $\lceil\log_\sigma m\rceil$-digit base-$\sigma$ representation of $t$ with every digit increased by $\sigma$. Denote $k=\lceil\log_\sigma m\rceil$ and $\gamma=\ell+k+1$ (the length of each block of $T$).
--
--   Let $X\in[0\,.\,.\,\sigma)^+$ be a nonempty string with $|X|\le\ell$, let $t=\text{prefix-rank}_W(m,X)$ be the number of strings of $W$ having $X$ as a prefix, and for $r\in[1\,.\,.\,t]$ let $i_r=\text{prefix-select}_W(r,X)$ be the index of the $r$-th such string (Definition 3.30). Let
--
--   $$b_X=\mathrm{RangeBeg}(\overline X\cdot c,\,T),\qquad e_X=\mathrm{RangeEnd}(\overline X\cdot c,\,T)$$
--
--   (Definition 3.1: $\mathrm{RangeBeg}(P,T)$ is the number of suffixes of $T$ that are lexicographically smaller than $P$, and $\mathrm{RangeEnd}(P,T)=\mathrm{RangeBeg}(P,T)+|\mathrm{Occ}(P,T)|$). Then:
--
--   1. $e_X-b_X=t$;
--   2. for every $r\in[1\,.\,.\,t]$,
--   $$\mathrm{SA}_T[b_X+r]=\gamma\, i_r-(k+|X|).$$
--
--   Thus the suffixes of $T$ starting with $\overline X\cdot c$ occupy the suffix-array interval $(b_X\,.\,.\,e_X]$, and they appear there in the order of the indices of the strings of $W$ that begin with $X$; the $r$-th of them starts inside the block of $W[i_r]$. This is the text construction behind the reductions from prefix extension access/mapping and prefix select queries to BWT, LF and SA queries.
--
--   **Formalization Note** Strings are lists of natural numbers with 1-based positions; $\mathrm{seq\text{-}to\text{-}str}_\sigma$ is the platform definition `seqToStr` (Definition 4.25) and $\overline X$ is `X.reverse`. $\mathrm{RangeBeg}$ is the published `rangeBeg`, and $\mathrm{RangeEnd}$ is written out as $\mathrm{RangeBeg}$ plus the number of $j\in[1\,.\,.\,|T|]$ with $j+|P|\le|T|+1$ and $T[j\,.\,.\,j+|P|)=P$. $\lceil\log_\sigma m\rceil$ is `Nat.clog σ m`; subtraction is on natural numbers (never truncated here).
-- source:
--   Kempa–Kociumaka, A Complete Characterization of Central String Queries in Compact Space, STOC 2027 submission (manuscript sha256 dea2f74f66f1bd686c8e3c6d4e11f36643253c3c86a04fc5faa1c3ac1c96f346), Lemma 4.26, pp.29–30 (PDF pp.30–31)

import Mathlib
import Definitions.hex_b3.hex_c8.Def_CentralStrQ_Strings
import Definitions.hex_eb.hex_54.Def_ConstTimeISA_Main_Prefix
import Definitions.hex_28.hex_ac.Def_CentralStrQ_Supplement_TextArrays
import Definitions.hex_e1.hex_c6.Def_CentralStrQ_Supp_SeqToStr

set_option autoImplicit false

namespace CentralStrQ.Supplement

open CentralStrQ ConstTimeISA.Main

/-- Kempa–Kociumaka, *A Complete Characterization of Central String Queries in Compact Space*, STOC 2027 submission (manuscript sha256 dea2f74f…c96f346), Lemma 4.26, pp.29–30 (PDF pp.30–31): "Let σ ∈ Z≥2. Let W[1..m] be a sequence of m ≥ σ strings of length ℓ ≥ 1 over alphabet [0..σ). Denote T = seq-to-str_σ(W) (Definition 4.25), k = ⌈log_σ m⌉, γ = ℓ + k + 1, and c = σ. Let X ∈ [0..σ)+ satisfy |X| ≤ ℓ, denote t = prefix-rank_W(m, X), and, for every r ∈ [1..t], denote i_r = prefix-select_W(r, X) (Definition 3.30). Denote b_X = RangeBeg(rev(X)·c, T) and e_X = RangeEnd(rev(X)·c, T) (Definition 3.1). Then: 1. It holds e_X − b_X = t. 2. For every r ∈ [1..t], it holds SA_T[b_X + r] = γ i_r − (k + |X|)."

**Formalization Note.** Strings are `List ℕ` with 1-based positions, `T ∈ [0..σ)^*` is `IsStr σ T`, `⌈log_{σ₂} σ₁⌉` is `Nat.clog σ₂ σ₁`. `rev(X)` (printed with an overline) is `X.reverse`. `seq-to-str_σ` is `seqToStr` (Definition 4.25, `Def_CentralStrQ_Supp_SeqToStr`). `RangeBeg` is the published `rangeBeg`; `RangeEnd(P, T) = RangeBeg(P, T) + |Occ(P, T)|` is written out with `Occ(P, T) = {j ∈ [1..|T|] : j + |P| ≤ |T| + 1 and T[j..j+|P|) = P}` (Definition 3.1, `factor T j (j + |P|) = T[j..j+|P|)`). `prefix-rank` and `prefix-select` are the published `prefixRank` and `prefixSelect`; `SA` is the published suffix array. -/
theorem lemma_4_26 (σ : ℕ) (hσ : 2 ≤ σ) (m ℓ : ℕ) (hσm : σ ≤ m) (hℓ : 1 ≤ ℓ)
    (W : List (List ℕ)) (hW : IsSeq σ m ℓ W) (X : List ℕ) (hX : IsStr σ X) (hXne : X ≠ [])
    (hXℓ : X.length ≤ ℓ) :
    let T := seqToStr σ W
    let k := Nat.clog σ m
    let γ := ℓ + k + 1
    let c := σ
    let t := prefixRank W m X
    let P := X.reverse ++ [c]
    let bX := rangeBeg P T
    let eX := rangeBeg P T + ((Finset.Icc 1 T.length).filter fun j =>
      j + P.length ≤ T.length + 1 ∧ factor T j (j + P.length) = P).card
    eX - bX = t ∧
      ∀ r : ℕ, 1 ≤ r → r ≤ t → SA T (bX + r) = γ * prefixSelect W r X - (k + X.length) := by sorry

end CentralStrQ.Supplement
