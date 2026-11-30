-- Prove2me | Theorems.hex_7c.hex_a6.Thm_CentralStrQ_observation_8_7
-- name    : CentralStrQ.observation_8_7
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:16:33.728274+00:00
-- url     : https://prove2.me/theorems/7ca66bb0-3aa8-54c6-8cbe-c54967437c9c
-- title:
--   Observation 8.7 — zeros preceding the ones of a unary LCP-profile encoding
-- statement:
--   Let $W[1\,.\,.\,m]$ be a sequence of strings, let $A[1\,.\,.\,m)$ be a sequence of nonnegative integers, and let $d\in\mathbb{Z}_{\ge1}$. Let $i\in[1\,.\,.\,m]$ satisfy $|W[i]|\ge d$, write $q(p)=\mathrm{profile}_{A,W}(i)[p]$ for the LCP profile of $i$ (Definition 8.1), and let
--   $$
--   U=\mathrm{unary\text{-}profile}_{A,W,d}(i)=1\cdot\bigodot_{p=d+1}^{|W[i]|}0^{\,q(p-1)-q(p)}\,1
--   $$
--   be its unary encoding starting at prefix length $d$ (Definition 8.4). Then for every $p\in[d\,.\,.\,|W[i]|]$ the $(p-d+1)$-th one of $U$ exists and is preceded in $U$ by exactly $q(d)-q(p)$ zeros. In particular, $U$ contains exactly $|W[i]|-d+1$ ones and exactly $q(d)-q(|W[i]|)$ zeros.
--
--   Thus the profile value $q(p)$ can be read off from the encoding: it equals $q(d)$ minus the number of zeros before the $(p-d+1)$-th one.
--
--   Differences from the source:
--   - encoding: "the $r$-th one of $U$" → $\mathrm{select}_U(r,1)$ (Definition 3.27), asserted to be a finite position $x$; "preceded by $z$ zeros" → $U[1\,.\,.\,x)$ contains $z$ zeros; reason: literal reading
--   - encoding: $\#\text{zeros}=q(d)-q(p)$ → $\#\text{zeros}+q(p)=q(d)$; reason: avoids natural-number subtraction; equivalent because $q$ is nonincreasing (Lemma 8.3)
--   - encoding: sequences $W[1\,.\,.\,m]$, $A[1\,.\,.\,m)$ → lists with 1-based access, $A$ of length $m-1$ over $\mathbb{N}$, strings over any type with decidable equality; reason: a Lean convention; same instances
-- source:
--   Kempa–Kociumaka, A Complete Characterization of Central String Queries in Compact Space, STOC 2027 submission (manuscript sha256 dea2f74f66f1bd686c8e3c6d4e11f36643253c3c86a04fc5faa1c3ac1c96f346), Observation 8.7, p.146 (PDF p.147)

import Mathlib
import Definitions.hex_b3.hex_c8.Def_CentralStrQ_Strings
import Definitions.hex_d5.hex_40.Def_CentralStrQ_LCPProfile
import Definitions.hex_40.hex_51.Def_CentralStrQ_PLCPBitvector

set_option autoImplicit false

namespace CentralStrQ

/-- Kempa–Kociumaka, *A Complete Characterization of Central String Queries in Compact Space*, STOC 2027 submission (manuscript sha256 dea2f74f…c96f346), Observation 8.7, p.146 (PDF p.147): "Let W[1..m] be a sequence of strings, let A[1..m) be a sequence of nonnegative integers, and let
d ∈ ℤ≥1. Let i ∈ [1..m] satisfy |W[i]| ≥ d, and denote U = unary-profile_{A,W,d}(i) (Definition 8.4).
For every p ∈ [d..|W[i]|], the (p − d + 1)th one of U is preceded by exactly
profile_{A,W}(i)[d] − profile_{A,W}(i)[p] zeros (Definition 8.1). In particular, U contains
|W[i]| − d + 1 ones and profile_{A,W}(i)[d] − profile_{A,W}(i)[|W[i]|] zeros."

**Formalization Note.** `W` is a list of `m` strings over any alphabet with decidable equality and
`A` a list of `m − 1` natural numbers, with 1-based access (`strAt`, `seqAt`). "The (r)th one of U" is
`select_U(r, 1)` (Definition 3.27), asserted to be finite; "preceded by exactly z zeros" says that
`U[1..x)` contains `z` zeros, where `x` is that position. The differences `q(d) − q(p)` are written
additively (`#zeros + q(p) = q(d)`), which is equivalent since the profile is nonincreasing (Lemma 8.3). -/
theorem observation_8_7 {α : Type} [DecidableEq α] (W : List (List α)) (A : List ℕ)
    (hA : A.length = W.length - 1) (d : ℕ) (hd : 1 ≤ d) (i : ℕ) (hi1 : 1 ≤ i)
    (hi : i ≤ W.length) (hdi : d ≤ (strAt W i).length) :
    (∀ p ∈ Finset.Icc d (strAt W i).length, ∃ x : ℕ,
        select (unaryProfile A W d i) (p - d + 1) true = (x : ℕ∞) ∧
        ((unaryProfile A W d i).take (x - 1)).count false + profile A W i p = profile A W i d) ∧
      (unaryProfile A W d i).count true = (strAt W i).length - d + 1 ∧
      (unaryProfile A W d i).count false + profile A W i (strAt W i).length =
        profile A W i d := by sorry

end CentralStrQ
