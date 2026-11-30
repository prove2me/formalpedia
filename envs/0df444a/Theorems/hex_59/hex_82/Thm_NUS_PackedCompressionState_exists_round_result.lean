-- Prove2me | Theorems.hex_59.hex_82.Thm_NUS_PackedCompressionState_exists_round_result
-- name    : NUS.PackedCompressionState.exists_round_result
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:27:37.790452+00:00
-- url     : https://prove2.me/theorems/598210ea-ac67-510e-bcd9-519a3c1c70a2
-- title:
--   Packed Compression State: exists round result
-- statement:
--   One complete nonterminal round of Section 4, including the anchor dichotomy,
--   common sampling when needed, forest contraction, and promotion of newly heavy blocks.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L3771-L3867
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L3771-L3867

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
open NUS.PackedCompressionState
variable {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}

theorem NUS.PackedCompressionState.exists_round_result (D₀ : ℝ) (m₀ : ℕ) (hD₀ : 0 < D₀)
    (hhigh : ∀ {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing} {C V : Type}
      [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
      (st : CompressionState S P C V) {M : ℤ}, st.CoreBound M → 1 ≤ M →
      (D : DepartingSystem P st.blocks) → max m₀ 16 ≤ Fintype.card V →
      (∀ i, ¬D.IsDirectAnchor i →
        Fintype.card V ≤ 8 * (D.easyLabels i).card ∨
        Fintype.card V ≤ 8 * (D.properTypes i).card) →
      ∃ T : Finset V, (T.card : ℝ) ≤ D₀ * Real.sqrt (Fintype.card V) ∧
        8 * ((st.promote T).isolatedLive (8 * M)).card ≤ Fintype.card V)
    [Fact p.Prime] (X : PackedCompressionState S P) (M : ℤ) (hM : X.st.CoreBound M)
    (hM1 : 1 ≤ M) (hp : 64 ≤ p)
    (L : ℕ) (hL : L = Nat.log 2 p / 3)
    (hlight : ∀ v, (X.st.blocks.block v).card < L)
    (hm : max m₀ 16 ≤ X.liveCard) : Nonempty (RoundResult X M L D₀) := by sorry
