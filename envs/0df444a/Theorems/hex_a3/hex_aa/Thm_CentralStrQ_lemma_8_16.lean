-- Prove2me | Theorems.hex_a3.hex_aa.Thm_CentralStrQ_lemma_8_16
-- name    : CentralStrQ.lemma_8_16
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:16:36.602523+00:00
-- url     : https://prove2.me/theorems/a3aa3458-4bb6-56f3-827e-82eacaf9c152
-- title:
--   Lemma 8.16 — binary labels preserve LCP profiles
-- statement:
--   Let $\sigma\in\mathbb{Z}_{\ge2}$ and $\ell\in\mathbb{Z}_{\ge0}$, let $W[1\,.\,.\,m]$ be a sequence of strings in $[0\,.\,.\,\sigma)^{\le\ell}$, and let $A[1\,.\,.\,m)$ be a sequence of nonnegative integers. Put $b=\lceil\log_2(\sigma+1)\rceil$ and let $Q[1\,.\,.\,m]$ be the binary strings of length $\ell b$ given by
--   $$
--   Q[j]=\mathrm{map}_{\sigma+1,2}\bigl(\mathrm{increase}_1(W[j])\cdot 0^{\ell-|W[j]|}\bigr)\qquad(j\in[1\,.\,.\,m]),
--   $$
--   where $\mathrm{increase}_1$ adds one to every symbol (Definition 4.8) and $\mathrm{map}_{\sigma+1,2}$ replaces every symbol by its $b$-bit binary representation, most significant bit first (Definition 4.10). Then for every $j\in[1\,.\,.\,m]$ and $p\in[0\,.\,.\,|W[j]|]$,
--   $$
--   \mathrm{profile}_{A,W}(j)[p]=\mathrm{profile}_{A,Q}(j)[p\,b]
--   $$
--   (Definition 8.1). In words: padding the labels with a fresh smallest symbol and writing them in binary preserves all LCP profiles, with prefix length $p$ of the original labels corresponding to prefix length $pb$ of the binary labels. This lets the faster construction of Section 8.5 refine binary labels one bit at a time.
--
--   Differences from the source:
--   - encoding: $\log$ → binary logarithm, $b$ = `Nat.clog 2 (σ + 1)`; $\mathrm{map}_{\sigma+1,2}$ → the platform definition `Supplement.mapStr`; reason: same objects
--   - encoding: sequences $W[1\,.\,.\,m]$, $A[1\,.\,.\,m)$ → lists with 1-based access, $A$ of length $m-1$, symbols in $\mathbb{N}$; reason: a Lean convention; same instances
-- source:
--   Kempa–Kociumaka, A Complete Characterization of Central String Queries in Compact Space, STOC 2027 submission (manuscript sha256 dea2f74f66f1bd686c8e3c6d4e11f36643253c3c86a04fc5faa1c3ac1c96f346), Lemma 8.16 (Binary labels), p.158 (PDF p.159)

import Mathlib
import Definitions.hex_b3.hex_c8.Def_CentralStrQ_Strings
import Definitions.hex_d5.hex_40.Def_CentralStrQ_LCPProfile
import Definitions.hex_28.hex_ac.Def_CentralStrQ_Supplement_TextArrays

set_option autoImplicit false

namespace CentralStrQ

/-- Kempa–Kociumaka, *A Complete Characterization of Central String Queries in Compact Space*, STOC 2027 submission (manuscript sha256 dea2f74f…c96f346), Lemma 8.16 (Binary labels), p.158 (PDF p.159): "Let σ ∈ ℤ≥2 and ℓ ∈ ℤ≥0, let W[1..m] be a sequence of strings in [0..σ)^{≤ℓ}, and let A[1..m)
be a sequence of nonnegative integers. Denote b = ⌈log(σ + 1)⌉, and let Q[1..m] be the sequence of
binary strings of length ℓb satisfying Q[j] = map_{σ+1,2}(increase_1(W[j]) · 0^{ℓ−|W[j]|}) for every
j ∈ [1..m] (Definitions 4.8 and 4.10). Then profile_{A,W}(j)[p] = profile_{A,Q}(j)[pb] holds for every
j ∈ [1..m] and p ∈ [0..|W[j]|] (Definition 8.1)."

**Formalization Note.** Symbols are natural numbers; `W ∈ ([0..σ)^{≤ℓ})^m` is the hypothesis that every
string of `W` has length at most `ℓ` and symbols below `σ`. `log` is binary, so `b = Nat.clog 2 (σ + 1)`;
`map_{σ+1,2}` is the platform's `Supplement.mapStr (σ + 1) 2` and `increase_1` is `increase 1`.
`A` has length `m − 1`; indices are 1-based (`strAt`, `seqAt`). -/
theorem lemma_8_16 (σ ℓ : ℕ) (hσ : 2 ≤ σ) (W : List (List ℕ)) (A : List ℕ)
    (hA : A.length = W.length - 1) (hW : ∀ w ∈ W, w.length ≤ ℓ ∧ ∀ x ∈ w, x < σ)
    (Q : List (List ℕ))
    (hQ : Q = W.map fun w =>
      Supplement.mapStr (σ + 1) 2 (increase 1 w ++ List.replicate (ℓ - w.length) 0))
    (j p : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ W.length) (hp : p ≤ (strAt W j).length) :
    profile A W j p = profile A Q j (p * Nat.clog 2 (σ + 1)) := by sorry

end CentralStrQ
