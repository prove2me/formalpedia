-- Prove2me | Theorems.hex_71.hex_24.Thm_SmithLCMForma_dvd_radical_of_squarefree
-- name    : SmithLCMForma.dvd_radical_of_squarefree
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:04:28.182647+00:00
-- url     : https://prove2.me/theorems/71244bad-ba0d-5adc-af07-a2ca83267e83
-- title:
--   Smith LCMForma: dvd radical of squarefree
-- statement:
--   Los divisores del radical son exactamente los divisores libres de cuadrados:
--       un `d` libre de cuadrados que divide a `n` tiene los mismos primos dentro de
--       los de `n`, y por eso divide al producto de todos ellos.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/SmithLCMForma.lean#L37-L42
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/SmithLCMForma.lean#L37-L42

import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic
import Definitions.hex_e5.hex_a3.Def_SmithLCMForma
set_option autoImplicit true
open ArithmeticFunction Finset UniqueFactorizationMonoid
open scoped ArithmeticFunction.Moebius
open SmithLCMForma
variable {R : Type*} [CommRing R]

theorem SmithLCMForma.dvd_radical_of_squarefree {d n : ℕ} (hn : n ≠ 0) (hd : d ∣ n) (hsq : Squarefree d) :
    d ∣ radical n := by sorry
