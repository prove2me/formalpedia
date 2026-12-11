-- Prove2me | Theorems.hex_98.hex_d8.Thm_Mata2024_Bridges_switchCanonicalPathwiseBarrier
-- name    : Mata2024.Bridges.switchCanonicalPathwiseBarrier
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:11:28.300748+00:00
-- url     : https://prove2.me/theorems/98d850ec-6cbf-50c4-9082-c2d6e6929e39
-- title:
--   Canonical pathwise reflection for the MAP
-- statement:
--   Canonical pathwise reflection for the MAP. The proof uses the stated pathwise and measurable hypotheses without strengthening the source model.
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

theorem Mata2024.Bridges.switchCanonicalPathwiseBarrier {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (x : ℝ) (b : E → ℝ) (hb : Barriers S b) :
    ∀ᵐ ω ∂S.Pmap i,
      let τ (n : ℕ) := (epoch S n ω : ℝ)
      let d (n : ℕ) := τ (n+1)-τ n
      let J (n : ℕ) := S.state n ω
      let W (n : ℕ) := S.driver (n,J n) ω
      let y (n : ℕ) (z : ℝ) (s : ℝ) := if s < 0 then 0 else z+W n s.toNNReal
      let CL (n : ℕ) (z : ℝ) (s : ℝ) := if 0 < b (J n) then Lst (y n z) (b (J n)) (s.toNNReal : ℝ)
        else (variationOnFromTo (W n) univ 0 s.toNNReal+W n s.toNNReal)/2+max z 0
      let CR (n : ℕ) (z : ℝ) (s : ℝ) := if 0 < b (J n) then Rst (y n z) (b (J n)) (s.toNNReal : ℝ)
        else (variationOnFromTo (W n) univ 0 s.toNNReal-W n s.toNNReal)/2+max (-z) 0
      let l (n : ℕ) (z : ℝ) := leftLim (CL n z) (d n)
      let r (n : ℕ) (z : ℝ) := leftLim (CR n z) (d n)
      let z : ℕ → ℝ := Nat.rec x (fun n y => y+W n (d n).toNNReal+S.mark (n,J n,J (n+1)) ω-l n y+r n y)
      ∃ L R : StieltjesFunction ℝ, (∀ t < 0, L t = 0) ∧ (∀ t < 0, R t = 0) ∧
        (∀ t ≥ 0, x+S.X t.toNNReal ω-L t+R t ∈ Icc 0 (b (S.H t.toNNReal ω))) ∧
        L.measure {t | 0 ≤ t ∧ x+S.X t.toNNReal ω-L t+R t = b (S.H t.toNNReal ω)}ᶜ = 0 ∧
        R.measure {t | 0 ≤ t ∧ x+S.X t.toNNReal ω-L t+R t = 0}ᶜ = 0 ∧
        L.measure ⟂ₘ R.measure ∧
        ∀ t : ℝ≥0, let n := segmentIndex S t ω
          L (t : ℝ) = (∑ j ∈ Finset.range n,l j (z j)) + CL n (z n) ((t : ℝ)-τ n) ∧
          R (t : ℝ) = (∑ j ∈ Finset.range n,r j (z j)) + CR n (z n) ((t : ℝ)-τ n) := by sorry
