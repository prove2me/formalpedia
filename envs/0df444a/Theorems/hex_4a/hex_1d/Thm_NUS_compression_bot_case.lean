-- Prove2me | Theorems.hex_4a.hex_1d.Thm_NUS_compression_bot_case
-- name    : NUS.compression_bot_case
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:32:21.215333+00:00
-- url     : https://prove2.me/theorems/4a1db7f6-a9cd-4b96-9268-e02dca5cf2b6
-- title:
--   NUS: compression bot case
-- statement:
--   The uncompressed initial state: the zero subgroup is primitive, and its quotient
--   has the images of the standard coordinate vectors as a basis.  This is also the
--   terminal construction whenever the requested corank estimate already allows `K = n`.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L26-L60
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L26-L60

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.compression_bot_case (C p n : ℕ) (S : MinimalNUS p n) (P : S.Pairing)
    (_hC : 0 < C)
    (hbound : (n : ℝ) ≤ C * (Real.sqrt n + n / Real.log p)) :
    ∃ (K : ℕ) (Q : Submodule ℤ (Fin n → ℤ)),
      Q ≤ S.colLat P ∧
      (∀ (v : Fin n → ℤ) (c : ℤ), c ≠ 0 → c • v ∈ Q → v ∈ Q) ∧
      Module.finrank ℤ Q = n - K ∧
      ((K : ℝ) ≤ C * (Real.sqrt n + n / Real.log p)) ∧
      ∃ b : Module.Basis (Fin K) ℤ ((Fin n → ℤ) ⧸ Q),
        ∀ i : Fin n,
          ∑ k, |b.repr (Submodule.Quotient.mk (Pi.single i 1)) k| ≤ (n : ℤ) ^ C := by sorry
