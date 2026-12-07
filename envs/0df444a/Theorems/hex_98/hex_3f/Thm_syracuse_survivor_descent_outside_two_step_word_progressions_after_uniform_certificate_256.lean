-- Prove2me | Theorems.hex_98.hex_3f.Thm_syracuse_survivor_descent_outside_two_step_word_progressions_after_uniform_certificate_256
-- name    : syracuse_survivor_descent_outside_two_step_word_progressions_after_uniform_certificate_256
-- status  : Open
-- author  : @ichxorya
-- created : 2026-12-07T05:14:44.96133+00:00
-- url     : https://prove2.me/theorems/983f06f9-2666-5c9f-bbca-24bdae925b09
-- title:
--   Remaining first-run survivors outside mixed two-step progression certificates — after the uniform $2^{256}$ certificate
-- statement:
--   This is the theorem `syracuse_survivor_descent_outside_two_step_word_progressions` with one more hypothesis.
--
--   Keep every hypothesis and the conclusion of `syracuse_survivor_descent_outside_two_step_word_progressions` exactly as stated there. In addition, assume that the residue class of $2^{k}q-1$ modulo $2^{256}$ carries **no** uniform affine descent certificate:
--
--   $$
--   \mathrm{cert}\bigl(256,\;(2^{k}q-1) \bmod 2^{256}\bigr)=\mathrm{false},
--   $$
--
--   where $\mathrm{cert}$ is the definition `syracuseAffineCertificate`. Under these hypotheses the same conclusion is claimed.
--
--   The certificate decides, by a finite computation on the residue alone, whether every member of the residue class modulo $2^{256}$ drops below itself under the Syracuse map. Every number whose class is certified is already handled by the proved theorem `syracuse_survivor_descent_of_affine_certificate`. So this statement is exactly what remains of the parent once all those classes are removed. In practice, the extra hypothesis excludes every $n$ whose Syracuse orbit provably drops below its start within the parity information carried by $n \bmod 2^{256}$, i.e. orbits that drop within roughly $400$ Collatz steps.
--
--   **Formalization Note** The statement is the parent statement with the hypothesis `hcert : syracuseAffineCertificate 256 ((2^k*q-1) % 2 ^ 256) = false` added before the colon.
-- source:
--   Open complement after applying the two-step case of the affine progression theorem within https://prove2.me/theorems/cfd3cec3-f964-4ae6-8673-04023262638a. ; residual sieve: R. Terras, Acta Arith. 30 (1976) 241-252 (coefficient stopping time)

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_86.hex_45.Def_syracuseOffsetMod
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Function.Iterate
import Definitions.hex_b6.hex_ea.Def_syracuseAffineCertificate

open Nat

theorem syracuse_survivor_descent_outside_two_step_word_progressions_after_uniform_certificate_256 (k q : ℕ)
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
    (hcert : syracuseAffineCertificate 256 ((2^k*q-1) % 2 ^ 256) = false) :
    ∃ t : ℕ, syracuseStep^[t] (ordCompl[2] (3^k*q-1)) < 2^k*q-1 := by sorry
