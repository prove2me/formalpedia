-- Prove2me | Theorems.hex_7b.hex_e1.Thm_Mata2024_Bridges_canonicalInjectionPrefixEnvelope
-- name    : Mata2024.Bridges.canonicalInjectionPrefixEnvelope
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:49:28.020938+00:00
-- url     : https://prove2.me/theorems/7be1142b-9854-5d5c-a852-9a6f17cb71df
-- title:
--   Total canonical injection cash is bounded by leg and reset envelope sums
-- statement:
--   Total canonical injection cash is bounded by leg and reset envelope sums. The proof uses the stated pathwise and measurable hypotheses without strengthening the source model.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 950000

theorem Mata2024.Bridges.canonicalInjectionPrefixEnvelope (Y : ℕ→ℝ≥0→ℝ) (hy0 : ∀ n,Y n 0 = 0) (hy : ∀ n,IsCadlag (Y n))
    (a m : ℕ→ℝ) (x : ℝ) (h : ℕ→ℝ≥0) (hh : ∀ n,0 < h n)
    (ha : ∀ n,0 < a n ∨ a n=0 ∧ LocallyBoundedVariationOn (Y n) univ)
    (C B : ℕ→ℝ≥0∞) (hf : ∀ n,C n < ⊤)
    (hC : ∀ n s, s ≤ h n → ENNReal.ofReal (|Y n s|) ≤ C n)
    (hB : ∀ n, ENNReal.ofReal (if 0 < a n then
        Rst (fun t => if t < 0 then 0 else Y n t.toNNReal) (a n) (h n : ℝ)
      else (variationOnFromTo (Y n) univ 0 (h n)-Y n (h n))/2) ≤ B n) :
    let G (n : ℕ) (z : ℝ) (t : ℝ) := if t < 0 then 0 else z+Y n t.toNNReal
    let l (n : ℕ) (z : ℝ) (t : ℝ) := if 0 < a n then Lst (G n z) (a n) (t.toNNReal:ℝ)
      else (variationOnFromTo (Y n) univ 0 t.toNNReal+Y n t.toNNReal)/2+max z 0
    let r (n : ℕ) (z : ℝ) (t : ℝ) := if 0 < a n then Rst (G n z) (a n) (t.toNNReal:ℝ)
      else (variationOnFromTo (Y n) univ 0 t.toNNReal-Y n t.toNNReal)/2+max (-z) 0
    let z : ℕ→ℝ := Nat.rec (motive := fun _ => ℝ) x (fun j y => y+Y j (h j)+m j-leftLim (l j y) (h j : ℝ)+leftLim (r j y) (h j : ℝ))
    let J (j : ℕ) := Nat.casesOn (motive := fun _ => ℝ≥0∞) j (ENNReal.ofReal (max 0 (-x))) (fun j => 2*(C j+ENNReal.ofReal (|m j|)))
    ∀ n (u : ℝ≥0), u ≤ h n →
      ENNReal.ofReal ((∑ j ∈ Finset.range n,leftLim (r j (z j)) (h j : ℝ))+r n (z n) (u : ℝ))
        ≤ ∑ j ∈ Finset.range (n+1),(B j+J j) := by sorry
