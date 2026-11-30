-- Prove2me | Theorems.hex_c4.hex_cb.Thm_NullCone_WeightedSwap_shin09_equal_rank_cutoff_limits
-- name    : NullCone.WeightedSwap.shin09_equal_rank_cutoff_limits
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T22:41:00.18505+00:00
-- url     : https://prove2.me/theorems/c4cb18c2-5099-46d5-b0e3-e7943d3cefb8
-- title:
--   Five signed limits at identical ranks in both area bands
-- statement:
--   Fix a common positive band weight $w$ and a relative boost factor $z$ with $\operatorname{Re}z<1$. Use the five explicit equal-rank cut families in the supplement to the SHIN09 audit. In each family the two finite cuts increase and exhaust their respective bands. At stage $n\ge1$, each band retains exactly $6n$ labels and the total mass is $12nw$ in every family.
--
--   With $a=w(1-\operatorname{Re}z)>0$, the five signed amplitudes in the order aligned, positive, zero, negative and opposed are
--   $$
--   a(6n,2,0,-2,-2n).
--   $$
--   They have limits $+\infty$, $2a$, $0$, $-2a$, and $-\infty$. The construction gives cutoff dependence even with both band ranks and the unnormalized mass fixed at each stage.
-- source:
--   Null-cone amplitude verification project (SHIN09), Phase 2 re-examination §2, with the equal-rank extension in https://github.com/SHIN09-git/null-cone-quantum-gravity-verification/pull/1, at commit 7b9a10536258715ca3032a1eabc710600aca3c2a.

import Definitions.hex_3e.hex_b3.Def_NullConeWeightedSwap
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Finset Filter Topology NullCone.WeightedSwap

theorem NullCone.WeightedSwap.shin09_equal_rank_cutoff_limits (w : ℝ) (z : ℂ) (hw : 0 < w) (hγ : z.re < 1) :
    (∀ (r : RankRoute) (k : ℕ),
      (firstBand k).card = 6 * (k + 1) ∧ (secondBand r k).card = 6 * (k + 1)) ∧
    (∀ r : RankRoute, Monotone firstBand ∧ Monotone (secondBand r) ∧
      ∀ i, ∃ k, i ∈ firstBand k ∧ i ∈ secondBand r k) ∧
    (∀ (r : RankRoute) (k : ℕ),
      signedAmplitude w w z (firstBand k) (secondBand r k) =
        w * (1 - z.re) * (rankValue r k : ℝ)) ∧
    Tendsto (fun k => signedAmplitude w w z (firstBand k) (secondBand .aligned k)) atTop atTop ∧
    Tendsto (fun k => signedAmplitude w w z (firstBand k) (secondBand .positive k))
      atTop (𝓝 (2 * w * (1 - z.re))) ∧
    Tendsto (fun k => signedAmplitude w w z (firstBand k) (secondBand .zero k)) atTop (𝓝 0) ∧
    Tendsto (fun k => signedAmplitude w w z (firstBand k) (secondBand .negative k))
      atTop (𝓝 (-(2 * w * (1 - z.re)))) ∧
    Tendsto (fun k => signedAmplitude w w z (firstBand k) (secondBand .opposed k)) atTop atBot := by sorry
