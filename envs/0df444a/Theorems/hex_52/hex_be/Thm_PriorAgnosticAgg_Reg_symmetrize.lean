-- Prove2me | Theorems.hex_52.hex_be.Thm_PriorAgnosticAgg_Reg_symmetrize
-- name    : PriorAgnosticAgg.Reg_symmetrize
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T15:28:19.398352+00:00
-- url     : https://prove2.me/theorems/52be0190-e04e-54c9-a787-d662c0d62ec6
-- title:
--   Symmetrizing an aggregator never increases worst-case regret
-- statement:
--   Let $\Pi$ be a class of instances closed under exchanging the experts and under mirroring the states $\theta\mapsto1-\theta$; for instance the general, conditionally independent or Blackwell-ordered class. Let $f$ be a Borel measurable aggregation function with $\mathrm{Reg}_\Pi[f]\le a$. Its symmetrization
--   $$f^{\mathrm{sym}}(x_1,x_2)=\frac{f(x_1,x_2)+f(x_2,x_1)+\big(1-f(1-x_1,1-x_2)\big)+\big(1-f(1-x_2,1-x_1)\big)}{4}$$
--   satisfies:
--   1. $f^{\mathrm{sym}}$ is a Borel measurable aggregation function;
--   2. it is symmetric: $f^{\mathrm{sym}}(x_1,x_2)=f^{\mathrm{sym}}(x_2,x_1)$;
--   3. it is self-dual: $f^{\mathrm{sym}}(1-x_1,1-x_2)=1-f^{\mathrm{sym}}(x_1,x_2)$;
--   4. $\mathrm{Reg}_\Pi[f^{\mathrm{sym}}]\le a$.
--
--   Hence, in each setting of the paper, the minimax regret is unchanged if one restricts to symmetric, self-dual aggregation rules. The log-odds rules $f_\alpha$ of Definition 3.1 belong to this family. The restriction to such rules is without loss of generality.
-- source:
--   arXiv:2604.24517v2, Section 2 (pp. 6-7: instances, reports x_i = E[theta|s_i], f^Bayes, regret L(f|Theta,pi), Reg_Pi[f]); Definition 3.1 (p. 8, symmetric log-odds aggregator f_alpha)

import Mathlib
import Definitions.hex_43.hex_2d.Def_PriorAgnosticAgg_SymInst

universe u
open MeasureTheory Set

namespace PriorAgnosticAgg
theorem Reg_symmetrize (f : ℝ → ℝ → ℝ) (hf : IsAggFn f) (hfm : Measurable (Function.uncurry f))
    (P : Instance.{u} → Prop) (hs : ∀ I, P I → P (swapInst I)) (hfl : ∀ I, P I → P (flipInst I))
    (a : ℝ) (ha : Reg.{u} f P ≤ (a : EReal)) :
    IsAggFn (symFn f) ∧ Measurable (Function.uncurry (symFn f)) ∧
      (∀ x₁ x₂, symFn f x₁ x₂ = symFn f x₂ x₁) ∧
      (∀ x₁ x₂, symFn f (1 - x₁) (1 - x₂) = 1 - symFn f x₁ x₂) ∧
      Reg.{u} (symFn f) P ≤ (a : EReal) := by sorry
end PriorAgnosticAgg
