-- Prove2me | Theorems.hex_8e.hex_b6.Thm_MounirSy_CyclicMeanAndMaximum
-- name    : MounirSy.CyclicMeanAndMaximum
-- status  : Proved
-- author  : @NeedMoCompute
-- created : 2026-12-19T13:50:07.554218+00:00
-- url     : https://prove2.me/theorems/8eb6ac99-df44-5436-be06-1748ee8ff755
-- title:
--   Mean and maximum representation counts in cyclic bases (Ding–Zhao 3.3 and 3.5)
-- statement:
--   For a basis $A+A=\mathbb Z/m\mathbb Z$, let $\sigma_A(t)$ count **ordered** pairs in $A^2$ summing to $t$, including equal summands. Write $b_m$ for the least size of a basis. The least mean of $\sigma_A$ is $\ell_m=b_m^2/m$. Write $R_m$ for the least possible maximum of $\sigma_A$ and $K_m$ for the least size among bases attaining $R_m$.
--
--   Prove that $\ell_m\to 2$ through all positive orders and that $K_m^2>m\ell_m$ for every sufficiently large $m$. These statements refute Conjectures 3.3 and 3.5 of [Ding and Zhao, §3](https://arxiv.org/pdf/2307.12311v6#page=6). The proposed lower bound on $K_m$ in Conjecture 3.4 remains separate.
-- source:
--   https://github.com/MounirSY4/mathematical-research/blob/v1.4.0/results/014-mean-peak/MeanPeak.lean#L5615-L5841

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Prod
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.LiminfLimsup

open Finset Filter
open scoped Topology

theorem MounirSy.CyclicMeanAndMaximum :
    let σ (m : ℕ) (A : Finset (ZMod m)) (t : ZMod m) :=
      ((A ×ˢ A).filter (fun p => p.1 + p.2 = t)).card
    let covers (m : ℕ) (A : Finset (ZMod m)) := ∀ t, 1 ≤ σ m A t
    let bound (m : ℕ) (A : Finset (ZMod m)) (c : ℕ) := ∀ t, σ m A t ≤ c
    let b (m : ℕ) := sInf {k : ℕ | ∃ A : Finset (ZMod m), covers m A ∧ A.card = k}
    let ell (m : ℕ) := (b m : ℝ)^2 / m
    let R (m : ℕ) := sInf {c : ℕ | ∃ A : Finset (ZMod m), covers m A ∧ bound m A c}
    let K (m : ℕ) := sInf {k : ℕ | ∃ A : Finset (ZMod m),
      covers m A ∧ bound m A (R m) ∧ A.card = k}
    Tendsto ell atTop (𝓝 2) ∧ (∀ᶠ m : ℕ in atTop, (m : ℝ) * ell m < (K m : ℝ)^2) := by sorry
