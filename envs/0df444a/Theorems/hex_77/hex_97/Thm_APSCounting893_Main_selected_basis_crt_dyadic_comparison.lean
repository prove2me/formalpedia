-- Prove2me | Theorems.hex_77.hex_97.Thm_APSCounting893_Main_selected_basis_crt_dyadic_comparison
-- name    : APSCounting893.Main.selected_basis_crt_dyadic_comparison
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:31:39.158627+00:00
-- url     : https://prove2.me/theorems/77974099-562e-50f1-ae0a-c7f2b1075363
-- title:
--   Exact dyadic CRT comparison for an arbitrary selected prime basis
-- statement:
--   Let $S$ be any finite set of primes below $N$, with product $M$, and let $X,Y<M$. At every selected prime $p$, suppose $h_p$ is a cofactor inverse:
--   $$
--   \left(\prod_{r\in S\setminus\{p\}}r\right)h_p\equiv1\pmod p.
--   $$
--   Define sums over ordinary indices below $N$, assigning zero outside $S$,
--   $$
--   A_X=\sum_{i<N,\ i\in S}\left\lfloor\frac{(X\bmod i)h_i\,2^H}{i}\right\rfloor,
--   \qquad
--   A_Y=\sum_{i<N,\ i\in S}\left\lfloor\frac{(Y\bmod i)h_i\,2^H}{i}\right\rfloor.
--   $$
--   If $2M(N+1)<2^H$, then
--   $$
--   X<Y\iff((A_X+N+1)\bmod2^H)+(N+1)<(A_Y+N+1)\bmod2^H.
--   $$
--
--   This applies to extended bases and to bases remaining after division, without requiring all primes below a bound to be selected. It includes the even prime, empty bases, and arbitrary inverse representatives satisfying the congruences.
-- source:
--   Hesse, Allender and Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, JCSS 65(4), 2002, Section 4, CRT representation and Lemma 4.3, pp. 9–10, https://www.cs.rutgers.edu/~allender/papers/division.pdf. The source uses arbitrary distinct short prime moduli; padding by unit moduli gives the ordinary index range and explicit dyadic error margin.

import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Basic
set_option autoImplicit false
open scoped BigOperators

theorem APSCounting893.Main.selected_basis_crt_dyadic_comparison (S : Finset ℕ) (N H X Y : ℕ)
    (hP : ∀ p ∈ S,p.Prime) (hBound : ∀ p ∈ S,p < N) (h : Fin N → ℕ)
    (hinv : ∀ i : Fin N,i.val ∈ S → ((∏ p ∈ S.erase i.val,p)*h i)%i.val=1%i.val)
    (hX : X < ∏ p ∈ S,p) (hY : Y < ∏ p ∈ S,p)
    (hprecision : 2*(∏ p ∈ S,p)*(N+1) < 2^H) :
    let A := ∑ i : Fin N,if i.val ∈ S then ((X%i.val)*h i)*2^H/i.val else 0
    let C := ∑ i : Fin N,if i.val ∈ S then ((Y%i.val)*h i)*2^H/i.val else 0
    X < Y ↔ (A+(N+1))%2^H+(N+1) < (C+(N+1))%2^H := by sorry
