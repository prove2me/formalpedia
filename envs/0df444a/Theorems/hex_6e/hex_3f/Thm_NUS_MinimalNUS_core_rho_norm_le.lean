-- Prove2me | Theorems.hex_6e.hex_3f.Thm_NUS_MinimalNUS_core_rho_norm_le
-- name    : NUS.MinimalNUS.core_rho_norm_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:28:34.516979+00:00
-- url     : https://prove2.me/theorems/6e3f800b-4c4f-5eb2-9107-4f0921110199
-- title:
--   Minimal NUS: core rho norm le
-- statement:
--   The Minimal NUS construction uses the core rho norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/FinalDeterminant.lean#L423-L459
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/FinalDeterminant.lean#L423-L459

import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Definitions.hex_d3.hex_9a.Def_NUSLean_FinalDeterminant
set_option autoImplicit false
open NUS
open Finset Matrix

theorem NUS.MinimalNUS.core_rho_norm_le {p n K : ℕ} (S : MinimalNUS p n)
    (P : S.Pairing) (Q : Submodule ℤ (Fin n → ℤ))
    (b : Module.Basis (Fin K) ℤ ((Fin n → ℤ) ⧸ Q)) (M : ℤ) (hM : 0 ≤ M)
    (hb : ∀ i : Fin n,
      ∑ k, |b.repr (Submodule.Quotient.mk (Pi.single i 1)) k| ≤ M)
    (t : Sym2 (Fin n)) :
    ∑ k, |b.repr (Submodule.Quotient.mk (S.rho P t)) k| ≤ 4 * M := by sorry
