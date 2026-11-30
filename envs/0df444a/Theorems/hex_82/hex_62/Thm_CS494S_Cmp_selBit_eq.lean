-- Prove2me | Theorems.hex_82.hex_62.Thm_CS494S_Cmp_selBit_eq
-- name    : CS494S.Cmp.selBit_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:27:01.782571+00:00
-- url     : https://prove2.me/theorems/8262d925-6553-5b8b-8009-10c85de05663
-- title:
--   Rank selection returns the $q$-th smallest key
-- statement:
--   Let $g\ge 1$ and let $k(0),\dots,k(g-1)$ be pairwise distinct natural numbers. For $a<g$ let $\mathrm{rank}(a)=\#\{b<g : k(b)<k(a)\}$. For $q<g$ and any bit index $t$,
--
--   $$\mathrm{selBit}(g,k,q,t)=\bigoplus_{a<g}\big([\mathrm{rank}(a)=q]\wedge \mathrm{bit}_t(k(a))\big)$$
--
--   equals bit $t$ of the $q$-th smallest key, i.e. of the element at position $q$ of the sorted list $\mathrm{sort}(k(0),\dots,k(g-1))$.
--
--   This is the selection step of the sorting circuit in Corollary 3.3: once all pairwise comparisons $[k(b)<k(a)]$ are available, the value written to output position $q$ of a group is obtained by one exact-count gate and one parity gate per bit, because exactly one key has rank $q$.
--
--   **Formalization Note.** The sorted list is `List.insertionSort (· ≤ ·)` of `List.ofFn k`, read at position $q$ with `getD`.
-- source:
--   Morrison Orozco, Sheffield, Williams, Computing faster with a full memory, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/494.pdf, Section 3.3, proof of Corollary 3.3 (constant-depth comparison [CSV84] and selection of the output value from the ordering)

import Definitions.hex_a4.hex_29.Def_CS494S_Cmp
import Mathlib.Data.List.Sort

namespace CS494S.Cmp
theorem selBit_eq (g : ℕ) (k : ℕ → ℕ) (hk : ∀ a b, a < g → b < g → k a = k b → a = b)
    (q t : ℕ) (hq : q < g) :
    selBit g k q t =
      (((List.ofFn (fun a : Fin g => k a)).insertionSort (· ≤ ·)).getD q 0).testBit t := by sorry
end CS494S.Cmp
