-- Prove2me | Theorems.hex_aa.hex_94.Thm_Helfgott_Farc_eq_book
-- name    : Helfgott.Farc_eq_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T08:19:45.944273+00:00
-- url     : https://prove2.me/theorems/aa944517-cf1d-5522-9d25-ea4c6f5404ad
-- title:
--   Character expansion of the arc mass Farc (book form)
-- statement:
--   对每个 β，把 Farc 的逐弧点质量展开成模 L 的 Dirichlet 特征和：Farc a δ₀ R x β = Σ_{Ψ mod L} ‖Schar Ψ⁻¹ a β‖² ⋅ (cond(Ψ)/φ(cond Ψ)) ⋅ (κ_{cond} ⋅ Gq (qt cond) (m_R(β)/qt cond))，其中 L 被所有 q ∈ Qset R 整除、a 支撑在与其互素的 n 上。这正是书稿 LargeSieveProof 中 Farc 的特征展开，把弧上的 Σ_{b∈Bset q}‖expSum‖² 用单位群上的特征正交性重写成特征平方和，再用 weight_sum 把 Σ_{q: cond|q} wq(q,c)/φ(q) 收成 Gq 权重。
-- source:
--   calr3/ternary-goldbach: TernaryGoldbach/MinorArcs/LargeSieveProof.lean, theorem Farc_eq (line 150)

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_1a.hex_0c.Def_Helfgott_LargeSieveArcs
import Definitions.hex_a9.hex_00.Def_Helfgott_LargeSieveFarc
import Definitions.hex_09.hex_d3.Def_Helfgott_LargeSieveWeights
open MeasureTheory Set Finset
open scoped BigOperators

namespace Helfgott

theorem Farc_eq_book {L : ℕ} [NeZero L] {a : ℕ → ℂ} {δ₀ R x β : ℝ} (hx : 0 < x)
    (hqL : ∀ q ∈ Qset R, q ∣ L) (ha : Summable fun n => ‖a n‖)
    (hcop : ∀ n, a n ≠ 0 → Nat.Coprime n L) :
    Farc a δ₀ R x β = ∑ Ψ : DirichletCharacter ℂ L, ‖Schar Ψ⁻¹ a β‖ ^ 2 *
      (Ψ.conductor / Ψ.conductor.totient *
        (kap Ψ.conductor * Gq (qt Ψ.conductor) ((mR δ₀ R x β : ℕ) / qt Ψ.conductor))) := by
  sorry

end Helfgott
