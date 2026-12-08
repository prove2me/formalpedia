-- Prove2me | Theorems.hex_bf.hex_e0.Thm_Helfgott_norm_sq_gaussSum_book
-- name    : Helfgott.norm_sq_gaussSum_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T09:27:52.637202+00:00
-- url     : https://prove2.me/theorems/bfe073dd-27d4-56f2-a4b3-4f03e74c6ada
-- title:
--   Squared modulus of a Gauss sum is the weight wq (book form)
-- statement:
--   特征的高斯和模长平方：对模 q 的 Dirichlet 特征 ψ，设 c 为其导子，则 |τ(ψ)|² = c（当 q/c 无平方因子且与 c 互素时），否则为 0。这正是书稿中权重 wq(q,c) 的取值——把 |τ|² 写成 wq 是后续 Σ_q wq(q,c)/φ(q) 折叠成 Gq 权重的关键一步。证明用 Montgomery–Vaughan 的诱导特征高斯和公式：ψ 是模 c 的本原特征 χ 经 r=q/c 提升而来，τ(ψ) = μ(r)·χ(r)·τ(χ)，再配合本原特征满足 |τ(χ)|² = c。
-- source:
--   calr3/ternary-goldbach: TernaryGoldbach/MinorArcs/Bombieri.lean, theorem norm_sq_gaussSum (line 135), with Prelim/GaussInduced.lean (gauss_induced, norm_sq_gaussSum_of_isPrimitive)

import Mathlib
open MeasureTheory Set Finset
open scoped BigOperators ArithmeticFunction.Moebius

namespace Helfgott

theorem norm_sq_gaussSum_book {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) :
    ‖gaussSum ψ ZMod.stdAddChar‖ ^ 2 = if Squarefree (q / ψ.conductor) ∧ Nat.Coprime (q / ψ.conductor) ψ.conductor then (ψ.conductor : ℝ) else 0 := by
  sorry

end Helfgott
