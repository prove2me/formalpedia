-- Prove2me | Theorems.hex_b2.hex_4c.Thm_syracuse_primitive_word_disjoint_block_diversity
-- name    : syracuse_primitive_word_disjoint_block_diversity
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-12T08:27:07.314581+00:00
-- url     : https://prove2.me/theorems/b24c975c-a678-5268-bd35-01ebc2f9fc5b
-- title:
--   Many distinct disjoint factors near one cut of a primitive Syracuse word at every admissible scale
-- statement:
--   Fix nonnegative integers $d,h$. There is $N>0$ with the following property. Let $w$ be a primitive word of positive integers, $p=|w|$, $D=2^{\sum w}-3^p>0$, and $K=D/\gcd(D,C(w))$ where $C(\varnothing)=0$ and $C(av)=3^{|v|}+2^a C(v)$. There is a cut $0\le a<p$ such that, for every integer $g\ge N$ with $Ng<p$ and $\lceil\log_2 K\rceil+\lfloor\log_2 p\rfloor+1\le hg$, and every integer $0\le t\le g$, the $N$ length-$g$ blocks starting at $a+t+jg$ for $0\le j<N$ include more than $d$ distinct words. Indices are taken modulo $p$. In particular $K=1$ is allowed and $g$ need not divide $p$.
-- source:
--   A Collatz campaign application of https://prove2.me/theorems/c0df0595-91d6-5c57-98fc-cabdd568c12b to positive words, using the logarithmic separation theorem https://prove2.me/theorems/4e77ff11-7a8f-5bb4-bcab-91d9a1e8d7a4.

import Mathlib
import Definitions.hex_86.hex_45.Def_syracuseOffsetMod

set_option autoImplicit false

theorem syracuse_primitive_word_disjoint_block_diversity :
    ∀ d h : ℕ, ∃ N : ℕ, 0 < N ∧
      ∀ w : List ℕ,
        (∀ a ∈ w, 0 < a) →
        (∀ t : ℕ, 0 < t → t < w.length → w.rotate t ≠ w) →
        3 ^ w.length < 2 ^ w.sum →
        let p := w.length
        let D := 2 ^ w.sum - 3 ^ p
        let K := D / Nat.gcd D (syracuseAffineConstant w)
        ∃ a : ℕ, a < p ∧ ∀ g : ℕ, N ≤ g → N*g < p →
          Nat.clog 2 K + Nat.log 2 p + 1 ≤ h*g →
            ∀ t : ℕ, t ≤ g →
              d < ((Finset.range N).image fun j =>
                List.ofFn fun i : Fin g => w.getD ((a+t+j*g+i.val) % p) 0).card := by sorry
