-- Prove2me | Theorems.hex_aa.hex_85.Thm_Mata2024_Bridges_switchObservableForecast
-- name    : Mata2024.Bridges.switchObservableForecast
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:52:35.121992+00:00
-- url     : https://prove2.me/theorems/aa859284-31f9-52e2-a3d7-fa5148fdd90c
-- title:
--   Switching cash forecast is measurable using only observations so far
-- statement:
--   Switching cash forecast is measurable using only observations so far. The proof uses the stated pathwise and measurable hypotheses without strengthening the source model.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1600000

theorem Mata2024.Bridges.switchObservableForecast {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (x : ℝ) (t : ℝ≥0)
    (Z B : ℝ≥0 → Ω → ℝ) (hZa : Adapted (S.Fmap i) Z) (hBa : Adapted (S.Fmap i) B)
    (hZc : ∀ ω, IsCadlag (fun t => Z t ω))
    (hBc : ∀ ω s, ContinuousWithinAt (fun u => B u ω) (Ici s) s)
    (K : Set ℝ) (hK : K.Finite) (hBK : ∀ ω s, B s ω ∈ K) :
    let τ (n : ℕ) (ω : Ω) := min t (epoch S n ω)
    let T (n : ℕ) (ω : Ω) := τ (n+1) ω-τ n ω
    let W (n : ℕ) (ω : Ω) (s : ℝ≥0) := Z (min t (τ n ω+s)) ω-Z (τ n ω) ω
    let b (n : ℕ) (ω : Ω) := B (τ n ω) ω
    let y (n : ℕ) (z : ℝ) (ω : Ω) (s : ℝ) := if s < 0 then 0 else z+W n ω s.toNNReal
    let C₁ (n : ℕ) (z : ℝ) (ω : Ω) (s : ℝ≥0) :=
      if 0 < b n ω then Lst (y n z ω) (b n ω) (s : ℝ)
      else (variationOnFromTo (W n ω) univ 0 s+W n ω s)/2+max z 0
    let C₂ (n : ℕ) (z : ℝ) (ω : Ω) (s : ℝ≥0) :=
      if 0 < b n ω then Rst (y n z ω) (b n ω) (s : ℝ)
      else (variationOnFromTo (W n ω) univ 0 s-W n ω s)/2+max (-z) 0
    let l (n : ℕ) (z : ℝ) (ω : Ω) := if T n ω = 0 then 0 else
      limUnder atTop (fun j : ℕ => C₁ n z ω (((T n ω : ℝ)-(1:ℝ)/((j : ℝ)+1)).toNNReal))
    let r (n : ℕ) (z : ℝ) (ω : Ω) := if T n ω = 0 then 0 else
      limUnder atTop (fun j : ℕ => C₂ n z ω (((T n ω : ℝ)-(1:ℝ)/((j : ℝ)+1)).toNNReal))
    let δ (n : ℕ) (ω : Ω) := Z (τ (n+1) ω) ω-Z (τ n ω) ω
    let z (n : ℕ) (ω : Ω) : ℝ := Nat.rec x (fun j a => a+δ j ω-l j a ω+r j a ω) n
    Measurable[S.Fmap i t] (fun ω => let n := segmentIndex S t ω
      (∑ j ∈ Finset.range n,l j (z j ω) ω)+C₁ n (z n ω) ω (t-τ n ω)) ∧
    Measurable[S.Fmap i t] (fun ω => let n := segmentIndex S t ω
      (∑ j ∈ Finset.range n,r j (z j ω) ω)+C₂ n (z n ω) ω (t-τ n ω)) := by sorry
