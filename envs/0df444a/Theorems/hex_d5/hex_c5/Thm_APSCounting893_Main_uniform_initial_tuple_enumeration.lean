-- Prove2me | Theorems.hex_d5.hex_c5.Thm_APSCounting893_Main_uniform_initial_tuple_enumeration
-- name    : APSCounting893.Main.uniform_initial_tuple_enumeration
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T02:08:31.351387+00:00
-- url     : https://prove2.me/theorems/d5c57da3-1f3c-5660-b6ef-3fb6c5ec7ded
-- title:
--   Uniform enumeration of bounded selected initial roots
-- statement:
--   Suppose the number of degree blocks $n(x)$ and each degree $d_i(x)$ are ordinary polynomial-time computable on binary inputs.
--
--   There are ordinary polynomial-time machines for a tuple count $D$, bound $B$, mixed-radix digit $\delta$ and selected integer root $c$. Their root outputs satisfy $c(x,t,i)\le B(x)$ on every input. Whenever $n(x)\le|x|$,
--   $$D(x)=\prod_{i<n(x)}d_i(x),\qquad B(x)=\sum_{i<n(x)}d_i(x).$$
--   For every valid tuple code $0\le t<D(x)$ and coordinate $i<n(x)$, the digit is exactly the coordinate of the actual finite-function mixed-radix bijection. Equivalently,
--   $$\delta_i(x,t)=\left\lfloor\frac{t}{\prod_{k<i}d_k(x)}\right\rfloor\bmod d_i(x).$$
--   The selected integer root is exactly
--   $$c_i(x,t)=\sum_{k<i}d_k(x)+\delta_i(x,t)+1.$$
--
--   These roots belong to the consecutive degree blocks used by the initial homotopy construction. The global bound is enforced on arbitrary inputs and is inactive on valid tuple codes, so the same total machines provide the bounded integer data needed for initial root-coordinate and inverse-Jacobian computation.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Lemma 5.2, printed p. 33 (PDF p. 35), indexing selected roots by [d_0] times ... times [d_(j-1)] and offsets e_i=sum_(k<i)d_k, and Lemma 5.4, printed pp. 34–35 (PDF pp. 36–37), using those selected integer roots in the uniform initial-data circuit. https://arxiv.org/pdf/2602.17904. The explicit binary mixed-radix decoder and total-output bound implement this enumeration for Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893, Theorem 6.4.

import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Mathlib.Algebra.BigOperators.Fin
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.uniform_initial_tuple_enumeration (n : Word → ℕ) (degree : Word × ℕ → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hd : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat) :
    ∃ (count bound : Word → ℕ) (digit root : Word × (ℕ × ℕ) → ℕ),
      ComputableTidilyInPolyTime count encBits encNat ∧
      ComputableTidilyInPolyTime bound encBits encNat ∧
      ComputableTidilyInPolyTime digit (encPair encBits (encPair encNat encNat)) encNat ∧
      ComputableTidilyInPolyTime root (encPair encBits (encPair encNat encNat)) encNat ∧
      (∀ (x : Word) (t i : ℕ),root (x,(t,i)) ≤ bound x) ∧
      ∀ x,n x ≤ x.length →
        count x=(∏ i : Fin (n x),degree (x,i.val)) ∧
        bound x=(∑ i : Fin (n x),degree (x,i.val)) ∧
        ∀ (t : Fin (∏ k : Fin (n x),degree (x,k.val))) (i : Fin (n x)),
          let c:=(finPiFinEquiv (n:=fun k : Fin (n x)=>degree (x,k.val))).symm t
          digit (x,(t.val,i.val))=(c i).val ∧
          root (x,(t.val,i.val))=(∑ k : Fin i.val,degree (x,k.val))+(c i).val+1 := by sorry
