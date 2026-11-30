-- Prove2me | Theorems.hex_c2.hex_6a.Thm_RamanujanLiftTower136_Tower_two_lift_splitting
-- name    : RamanujanLiftTower136.Tower.two_lift_splitting
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:10:26.496894+00:00
-- url     : https://prove2.me/theorems/c26ad8d6-d515-579e-b834-b5a7bc9df147
-- title:
--   Symmetric/antisymmetric splitting of a signed $2$-lift: $\hat A\simeq A\oplus B$
-- statement:
--   This is the linear-algebra core of the direct-sum decomposition $A_{n+1,p}\simeq A_{n,p}\oplus B_{n,p}$ in Proposition 6.2.
--
--   **Setting.** Let $V$ be a set of base vertices and let $f_1,\dots,f_d:V\to V$ be neighbor maps. Let $\beta:V\times\{1,\dots,d\}\to\{0,1\}$ be lift bits, and write $\sigma(t,j)=(-1)^{\beta(t,j)}$. The lifted graph has vertex set $V\times\{0,1\}$, and its edge labelled $j$ goes
--   $$(t,b)\mapsto\big(f_j(t),\,b\oplus\beta(t,j)\big).$$
--   Its adjacency operator is
--   $$(\hat A H)(t,b)=\sum_{j=1}^{d}H\big(f_j(t),\,b\oplus\beta(t,j)\big).$$
--
--   **Statement.**
--
--   1. On a fiber-symmetric function $H(t,b)=h(t)$, the lifted operator acts as the base operator:
--   $$(\hat AH)(t,b)=\sum_j h(f_j(t)).$$
--
--   2. On a fiber-antisymmetric function $H(t,b)=(-1)^b h(t)$, it acts as the signed operator:
--   $$(\hat AH)(t,b)=(-1)^b\sum_j\sigma(t,j)\,h(f_j(t)).$$
--
--   3. Every function on $V\times\{0,1\}$ is the sum of a fiber-symmetric and a fiber-antisymmetric function.
--
--   Applied with $V=\mathbb Z/2^n$, the maps $f_j \bmod 2^n$ and the lift bits $\beta_n(t,j)$ of (6.4), this shows that $A_{n+1,p}$ acts as $A_{n,p}$ on the fiber-symmetric functions and as $B_{n,p}$ on the fiber-antisymmetric ones.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 6, proof of Proposition 6.2: 'The functions on the lifted vertices split into functions constant on each fiber and functions that change sign between its two points. In the first subspace the adjacency action is A_{n,p}. In the second it is B_{n,p}. This proves the direct sum.' (equation (6.5))

import Mathlib

theorem RamanujanLiftTower136.Tower.two_lift_splitting :
    ∀ {V : Type} {d : ℕ} (f : Fin d → V → V) (β : V → Fin d → Bool),
      (∀ (h : V → ℂ) (t : V) (b : Bool),
        (∑ j, (fun x : V × Bool => h x.1) (f j t, xor b (β t j))) = ∑ j, h (f j t)) ∧
      (∀ (h : V → ℂ) (t : V) (b : Bool),
        (∑ j, (fun x : V × Bool => (if x.2 then (-1 : ℂ) else 1) * h x.1) (f j t, xor b (β t j))) =
          (if b then (-1 : ℂ) else 1) * ∑ j, (if β t j then (-1 : ℂ) else 1) * h (f j t)) ∧
      (∀ H : V × Bool → ℂ, ∃ hs ha : V → ℂ,
        ∀ x, H x = hs x.1 + (if x.2 then (-1 : ℂ) else 1) * ha x.1) := by sorry
