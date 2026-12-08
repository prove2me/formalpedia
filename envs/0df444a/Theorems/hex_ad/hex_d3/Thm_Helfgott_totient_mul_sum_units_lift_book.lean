-- Prove2me | Theorems.hex_ad.hex_d3.Thm_Helfgott_totient_mul_sum_units_lift_book
-- name    : Helfgott.totient_mul_sum_units_lift_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T09:59:46.898869+00:00
-- url     : https://prove2.me/theorems/add30812-4534-5843-91b2-86366d085513
-- title:
--   Bombieri identity lifted to a common modulus L (book form)
-- statement:
--   把模 q 的 Bombieri 恒等式提升到公共模 L（q ∣ L，且 aₙ 支撑在 (n,L)=1 的 n 上）：φ(q)·Σ_{b ∈ (Z/q)⁎}|S(b/q+β)|² = Σ_{Ψ mod L, cond Ψ ∣ q} wq(q, cond Ψ)·|S_{Ψ⁻¹}(β)|²。做法是把模 q 的特征和按 changeLevel 视为模 L 中导子整除 q 的特征，并逐项用 |τ(Ψ)|² = wq(q,cond) 替换。
-- source:
--   calr3/ternary-goldbach: TernaryGoldbach/MinorArcs/Bombieri.lean, theorem totient_mul_sum_units_lift (line 189)

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_09.hex_d3.Def_Helfgott_LargeSieveWeights
import Definitions.hex_1a.hex_0c.Def_Helfgott_LargeSieveArcs
import Definitions.hex_a9.hex_00.Def_Helfgott_LargeSieveFarc
open MeasureTheory Set Finset
open scoped BigOperators

namespace Helfgott

theorem totient_mul_sum_units_lift_book {q L : ℕ} [NeZero q] [NeZero L] (hqL : q ∣ L) {a : ℕ → ℂ}
    (ha : Summable fun n => ‖a n‖) (hcop : ∀ n, a n ≠ 0 → Nat.Coprime n L) (β : ℝ) :
    (q.totient : ℝ) * ∑ b ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit, ‖expSum a (((((b.val : ℝ) / (q : ℝ) + β : ℝ))) : AddCircle (1 : ℝ))‖ ^ 2 = ∑ Ψ : DirichletCharacter ℂ L, (if Ψ.conductor ∣ q then wq q Ψ.conductor else 0) * ‖Schar Ψ⁻¹ a β‖ ^ 2 := by
  sorry

end Helfgott
