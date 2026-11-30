-- Prove2me | Theorems.hex_d5.hex_2f.Thm_NUS_exists_high_anchor_sample
-- name    : NUS.exists_high_anchor_sample
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:26:44.5536+00:00
-- url     : https://prove2.me/theorems/d52f65ea-8cef-5d5d-b188-e7c5ba9e0542
-- title:
--   NUS: exists high anchor sample
-- statement:
--   The NUS construction uses the exists high anchor sample property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L2397-L2496
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L2397-L2496

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.exists_high_anchor_sample :
    ∃ (D₀ : ℝ) (m₀ : ℕ), 0 < D₀ ∧
      ∀ {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing} {C V : Type}
        [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
        (st : CompressionState S P C V) {M : ℤ}, st.CoreBound M → 1 ≤ M →
        (D : DepartingSystem P st.blocks) →
        max m₀ 16 ≤ Fintype.card V →
        (∀ i, ¬D.IsDirectAnchor i →
          Fintype.card V ≤ 8 * (D.easyLabels i).card ∨
          Fintype.card V ≤ 8 * (D.properTypes i).card) →
        ∃ T : Finset V, (T.card : ℝ) ≤ D₀ * Real.sqrt (Fintype.card V) ∧
          8 * ((st.promote T).isolatedLive (8 * M)).card ≤ Fintype.card V := by sorry
