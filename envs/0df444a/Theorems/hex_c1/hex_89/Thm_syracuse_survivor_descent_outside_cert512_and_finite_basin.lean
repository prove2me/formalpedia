-- Prove2me | Theorems.hex_c1.hex_89.Thm_syracuse_survivor_descent_outside_cert512_and_finite_basin
-- name    : syracuse_survivor_descent_outside_cert512_and_finite_basin
-- status  : Open
-- author  : @holgerdell
-- created : 2026-12-08T15:28:09.400198+00:00
-- url     : https://prove2.me/theorems/c1897ff7-451c-5ac7-9d91-14185a3a260c
-- title:
--   Surviving Syracuse runs outside the 512-bit certificate and finite convergence basin
-- statement:
--   Keep the hypotheses of the parent Syracuse survivor descent problem. Write $n=2^kq-1$ and let $y$ be the odd part of $3^kq-1$. Assume also that the uniform affine descent certificate at width 512 fails for the class of $n$, and that every Syracuse iterate of $y$ is at least 1,241,513,984. Show that some Syracuse iterate of $y$ lies strictly below $n$.
-- source:
--   Residual of https://prove2.me/theorems/983f06f9-2666-5c9f-bbca-24bdae925b09 after the affine certificate and the finite coprime-to-six convergence theorem.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_86.hex_45.Def_syracuseOffsetMod
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Function.Iterate
import Definitions.hex_b6.hex_ea.Def_syracuseAffineCertificate

open Nat

theorem syracuse_survivor_descent_outside_cert512_and_finite_basin (k q : ℕ)
    (hk : 4 ≤ k) (hq : 0 < q) (hodd : ¬2 ∣ q)
    (hsurvives : 2^k*q-1 ≤ ordCompl[2] (3^k*q-1))
    (hmiss : ¬∃ s b : ℕ, 0 < s ∧ 2^(k+s) < (3:ℕ)^k ∧
      2^(k+s+b) ≤ (3:ℕ)^(k+1) ∧ (3:ℕ)^(k+1) < 2^(k+s+b+1) ∧
      2^(s+b+1)+2^s+3 ≤ q ∧
      (3^(k+1)*q+2^s) % 2^(s+b+1) = 3 % 2^(s+b+1))
    (houtside : ¬(6 ≤ k ∧ (3^(k-1)*q) % 4^(2*k+1) = 1))
    (hnocert : ¬(∃ s d : ℕ, 0 < s ∧ 1+2^s < 3^k*q ∧
      let p := 2^(s+1)*4^d
      let u := (3^k*q-(1+2^s))/p
      (3^k*q) % p = (1+2^s) % p ∧ 2+2*(3^d*u) < 2^k*q))
    (hnomixed : ¬(∃ w : List ℕ, w.head? = some 1 ∧ (∃ a ∈ w, 3 ≤ a) ∧
      (∀ a : ℕ, a ∈ w → 0 < a) ∧
      let y := ordCompl[2] (3^k*q-1)
      let B := 3^w.length*y+syracuseAffineConstant w
      B % 2^(w.sum+1) = 2^w.sum ∧ B < 2^w.sum*(2^k*q-1)))
    (hnoprogression : ¬(∃ a b : ℕ, 2 ≤ a ∧ 0 < b ∧ a ≠ b ∧
      let y := ordCompl[2] (3^k*q-1)
      let P := 2^(a+b+1)
      let r := y%P
      List.ofFn (fun i : Fin 2 => (3*syracuseStep^[i.val] r+1).factorization 2) = [a,b] ∧
      syracuseStep^[2] r + 18*(y/P) < 2^k*q-1))
    (hcert : syracuseAffineCertificate 256 ((2^k*q-1) % 2 ^ 256) = false)
    (hcert512 : syracuseAffineCertificate 512 ((2^k*q-1) % 2 ^ 512) = false)
    (hbasin : ∀ t : ℕ, 1241513984 ≤ syracuseStep^[t] (ordCompl[2] (3^k*q-1))) :
    ∃ t : ℕ, syracuseStep^[t] (ordCompl[2] (3^k*q-1)) < 2^k*q-1 := by sorry
