-- Prove2me | Theorems.hex_bb.hex_03.Thm_Mata2024_Bridges_switchActualForecastAgreement
-- name    : Mata2024.Bridges.switchActualForecastAgreement
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:52:35.712414+00:00
-- url     : https://prove2.me/theorems/bb03b08e-4b4f-51af-a822-d05af5df3741
-- title:
--   Observations identify the actual canonical switching regulators
-- statement:
--   Observations identify the actual canonical switching regulators. The proof uses the stated pathwise and measurable hypotheses without strengthening the source model.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem Mata2024.Bridges.switchActualForecastAgreement {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (x : ℝ) (t : ℝ≥0) (b : E → ℝ) (hb : Barriers S b)
    (Z B : ℝ≥0 → Ω → ℝ) (hZ : ∀ᵐ ω ∂S.Pmap i,∀ u,Z u ω = S.X u ω)
    (hB : ∀ᵐ ω ∂S.Pmap i,∀ u,B u ω = b (S.H u ω)) :
    ∀ᵐ ω ∂S.Pmap i,
      let ep (n : ℕ) := epoch S n ω
      let τ (n : ℕ) := min t (ep n)
      let T (n : ℕ) := τ (n+1)-τ n
      let a (n : ℕ) := b (S.state n ω)
      let a' (n : ℕ) := B (τ n) ω
      let N := segmentIndex S t ω
      let Y (n : ℕ) := S.driver (n,S.state n ω) ω
      let W (n : ℕ) (u : ℝ≥0) := Z (min t (τ n+u)) ω-Z (τ n) ω
      let J (n : ℕ) := Y n (S.hold n ω)+S.mark (n,S.state n ω,S.state (n+1) ω) ω
      let J' (n : ℕ) := Z (τ (n+1)) ω-Z (τ n) ω
      let C₁ (p : ℝ≥0→ℝ) (v z : ℝ) (s : ℝ≥0) :=
        if 0 < v then Lst (fun u => if u < 0 then 0 else z+p u.toNNReal) v (s : ℝ)
        else (variationOnFromTo p univ 0 s+p s)/2+max z 0
      let C₂ (p : ℝ≥0→ℝ) (v z : ℝ) (s : ℝ≥0) :=
        if 0 < v then Rst (fun u => if u < 0 then 0 else z+p u.toNNReal) v (s : ℝ)
        else (variationOnFromTo p univ 0 s-p s)/2+max (-z) 0
      let l (j : ℕ) (z : ℝ) := leftLim (fun s : ℝ => C₁ (Y j) (a j) z s.toNNReal) (S.hold j ω : ℝ)
      let r (j : ℕ) (z : ℝ) := leftLim (fun s : ℝ => C₂ (Y j) (a j) z s.toNNReal) (S.hold j ω : ℝ)
      let q (j k : ℕ) := (((T j : ℝ)-(1:ℝ)/((k : ℝ)+1)).toNNReal)
      let l' (j : ℕ) (z : ℝ) := if T j = 0 then 0 else
        limUnder atTop (fun k => C₁ (W j) (a' j) z (q j k))
      let r' (j : ℕ) (z : ℝ) := if T j = 0 then 0 else
        limUnder atTop (fun k => C₂ (W j) (a' j) z (q j k))
      let z : ℕ → ℝ := Nat.rec x (fun j y => y+J j-l j y+r j y)
      let z' : ℕ → ℝ := Nat.rec x (fun j y => y+J' j-l' j y+r' j y)
      ((∑ j ∈ Finset.range N,l j (z j))+C₁ (Y N) (a N) (z N) (t-ep N) =
        (∑ j ∈ Finset.range N,l' j (z' j))+C₁ (W N) (a' N) (z' N) (t-τ N)) ∧
      ((∑ j ∈ Finset.range N,r j (z j))+C₂ (Y N) (a N) (z N) (t-ep N) =
        (∑ j ∈ Finset.range N,r' j (z' j))+C₂ (W N) (a' N) (z' N) (t-τ N)) := by sorry
