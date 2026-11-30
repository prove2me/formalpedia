-- Prove2me | Theorems.hex_98.hex_68.Thm_NUS_CompressionState_finish
-- name    : NUS.CompressionState.finish
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:40:30.738475+00:00
-- url     : https://prove2.me/theorems/9868bc1e-ba92-4dc2-99ce-0cfdcea161ad
-- title:
--   Compression State: finish
-- statement:
--   Once no live representative remains, a compression state is exactly the subgroup
--   and bounded quotient basis required by Proposition 4.1.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L4071-L4116
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L4071-L4116

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS
attribute [instance] PackedCompressionState.fintypeC PackedCompressionState.decEqC
  PackedCompressionState.fintypeV PackedCompressionState.decEqV

theorem NUS.CompressionState.finish {p n E : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
    {C : Type*} [Fintype C] [DecidableEq C]
    (st : CompressionState S P C Empty)
    (hcard : ((Fintype.card C : ℕ) : ℝ) ≤
      E * (Real.sqrt n + n / Real.log p))
    (hnorm : ∀ a : Fin n,
      ∑ c : C,
        |st.basis.repr (Submodule.Quotient.mk (Pi.single a 1)) (Sum.inl c)| ≤
          (n : ℤ) ^ E) :
    ∃ (K : ℕ) (Q : Submodule ℤ (Fin n → ℤ)),
      Q ≤ S.colLat P ∧
      (∀ (v : Fin n → ℤ) (c : ℤ), c ≠ 0 → c • v ∈ Q → v ∈ Q) ∧
      Module.finrank ℤ Q = n - K ∧
      ((K : ℝ) ≤ E * (Real.sqrt n + n / Real.log p)) ∧
      ∃ b : Module.Basis (Fin K) ℤ ((Fin n → ℤ) ⧸ Q),
        ∀ i : Fin n,
          ∑ k, |b.repr (Submodule.Quotient.mk (Pi.single i 1)) k| ≤
            (n : ℤ) ^ E := by sorry
