-- Prove2me | Theorems.hex_9c.hex_9e.Thm_NUS_MinimalNUS_p_dvd_quotient_minor
-- name    : NUS.MinimalNUS.p_dvd_quotient_minor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:28:33.345303+00:00
-- url     : https://prove2.me/theorems/9c9ebf32-50d0-479a-a337-44cf45181c81
-- title:
--   Minimal NUS: p dvd quotient minor
-- statement:
--   The nonzero core minor is still a maximal collision-lattice minor after adjoining
--   a basis of `Q`; hence it is divisible by `p`.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/FinalDeterminant.lean#L330-L384
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/FinalDeterminant.lean#L330-L384

import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Definitions.hex_d3.hex_9a.Def_NUSLean_FinalDeterminant
set_option autoImplicit false
open NUS
open Finset Matrix

theorem NUS.MinimalNUS.p_dvd_quotient_minor {p n K : ℕ} [Fact p.Prime]
    (S : MinimalNUS p n) (P : S.Pairing)
    (Q : Submodule ℤ (Fin n → ℤ)) (hQ : Q ≤ S.colLat P)
    (hQr : Module.finrank ℤ Q = n - K)
    (b : Module.Basis (Fin K) ℤ ((Fin n → ℤ) ⧸ Q))
    (hKn : K ≤ n) (hK1 : 1 ≤ K)
    (t : Fin (K - 1) → Sym2 (Fin n)) (c : Fin ((K - 1) + 1)) :
    (p : ℤ) ∣ (Matrix.of fun i j =>
      b.repr (Submodule.Quotient.mk (S.rho P (t i)))
        (finCongr (Nat.sub_add_cancel hK1) (c.succAbove j))).det := by sorry
