-- Prove2me | Theorems.hex_d9.hex_10.Thm_FeinbergLiang_ACOE_arzela_ascoli_seq_real
-- name    : FeinbergLiang.ACOE.arzela_ascoli_seq_real
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:16:51.001349+00:00
-- url     : https://prove2.me/theorems/d9109af2-1345-5f71-bb65-9af6a3f927ab
-- title:
--   Arzelà–Ascoli for sequences of real functions on the line
-- statement:
--   Let $f_n:\mathbb R\to\mathbb R$ be an equicontinuous sequence that is pointwise bounded. Then there are a subsequence $f_{n_k}$ and a continuous $g$ such that $f_{n_k}\to g$ uniformly on every compact subset of $\mathbb R$.
--
--   This is the Arzelà–Ascoli step in the proof of Theorem 3.2(i).
-- source:
--   Feinberg–Liang 2022, proof of Theorem 3.2(i), p. 574 (Arzelà–Ascoli) (Feinberg–Liang 2022, On the optimality equation for average cost MDPs and its validity for inventory control, Ann. Oper. Res. 317, https://arxiv.org/abs/1609.08252)

import Mathlib
import Definitions.hex_19.hex_c7.Def_FeinbergLiang_ACOE_MDP
import Definitions.hex_4c.hex_59.Def_FeinbergLiang_ACOE_Inventory
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal

namespace FeinbergLiang.ACOE

theorem arzela_ascoli_seq_real (f : ℕ → ℝ → ℝ) (hf : Equicontinuous f)
    (hb : ∀ x, BddAbove (Set.range fun n => |f n x|)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ g : ℝ → ℝ, Continuous g ∧
      ∀ C : Set ℝ, IsCompact C → TendstoUniformlyOn (fun k => f (ψ k)) g atTop C := by sorry

end FeinbergLiang.ACOE
