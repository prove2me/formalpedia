-- Prove2me | Theorems.hex_65.hex_ac.Thm_Mata2024_Bridges_switchContinuationTermMean
-- name    : Mata2024.Bridges.switchContinuationTermMean
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:37:11.880815+00:00
-- url     : https://prove2.me/theorems/65ac6fbf-fc88-5151-a34e-a621ab69bc06
-- title:
--   Switch Continuation Term Mean
-- statement:
--   Switch Continuation Term Mean. Exact supporting result for the fixed-barrier regime-switching restart and discounted continuation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem Mata2024.Bridges.switchContinuationTermMean {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β)
    (b : E → ℝ) (hb : Barriers S b) (i j : E) (hij : i ≠ j) (x : ℝ)
    (B : ℝ≥0×(ℝ×(ℝ≥0→ℝ)) → ℝ) (hmB : Measurable B)
    (hB : ∀ (u : ℝ) (Y : ℝ≥0→ℝ), Y 0 = 0 → IsCadlag Y →
        (0 < b i ∨ b i = 0 ∧ LocallyBoundedVariationOn Y univ) → ∀ T > (0:ℝ≥0),
        let y (s : ℝ) := if s < 0 then 0 else u+Y s.toNNReal
        let l (s : ℝ≥0) := if 0 < b i then Lst y (b i) (s : ℝ)
          else (variationOnFromTo Y univ 0 s+Y s)/2+max u 0
        let r (s : ℝ≥0) := if 0 < b i then Rst y (b i) (s : ℝ)
          else (variationOnFromTo Y univ 0 s-Y s)/2+max (-u) 0
        B (T,u,Y) = u+Y T-leftLim (fun s : ℝ => l s.toNNReal) (T:ℝ)+leftLim (fun s : ℝ => r s.toNNReal) (T:ℝ))
    (hmL : Measurable (fun u => switchNPV S j (switchBarrier S j b u).L))
    (hmR : Measurable (fun u => switchNPV S j (switchBarrier S j b u).R)) :
    let Tlaw := (expMeasure (exitRate S i)).map Real.toNNReal
    let Dlaw := (S.Psingle i).map (fun ω t => (S.single i).X t ω)
    let p := S.rate i j / exitRate S i
    let μ := (ENNReal.ofReal p • Tlaw).prod (Dlaw.prod (S.jumpLaw i j))
    let w (a : ℝ≥0×(ℝ≥0→ℝ)×ℝ) := ENNReal.ofReal (Real.exp (-S.q i*(a.1:ℝ)))
    let y (a : ℝ≥0×(ℝ≥0→ℝ)×ℝ) := B (a.1,x,a.2.1)+a.2.2
    let ℓ := ∫⁻ a,w a*switchNPV S j (switchBarrier S j b (y a)).L ∂μ
    let ρ := ∫⁻ a,w a*switchNPV S j (switchBarrier S j b (y a)).R ∂μ
    let H (u : ℝ) := ∫ z,affineExtend β (Vb S β b) (u+z) j ∂S.jumpLaw i j
    let U (t : ℝ) (ω : Ω) := Real.exp (-(S.q i+exitRate S i)*t) *
      H (reserve (S.single i) x (barrier (S.single i) (b i) x) t.toNNReal ω)
    ℓ < ⊤ → ρ < ⊤ →
      (ℓ.toReal-β*ρ.toReal = p*exitRate S i *
        fullOccupation (S.single i) (S.q i+exitRate S i) x (barrier (S.single i) (b i) x) H) ∧
      (p ≠ 0 → (∀ᵐ ω ∂S.Psingle i, IntegrableOn (fun t => U t ω) (Ici (0:ℝ))) ∧
        Integrable (fun ω => ∫ t in Ici (0:ℝ),U t ω) (S.Psingle i)) := by sorry
