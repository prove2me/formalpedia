-- Prove2me | Theorems.hex_c5.hex_e6.Thm_Mata2024_Bridges_switchCashDPPParts
-- name    : Mata2024.Bridges.switchCashDPPParts
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:38:24.962021+00:00
-- url     : https://prove2.me/theorems/c5e60602-ecc0-5c65-aa87-372443aec7c0
-- title:
--   Switch Cash DPP Parts
-- statement:
--   Switch Cash DPP Parts. Exact supporting result for the fixed-barrier regime-switching restart and discounted continuation.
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

theorem Mata2024.Bridges.switchCashDPPParts {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β)
    (i : E) (x : ℝ) (b : E → ℝ) (hb : Barriers S b)
    (B : E → ℝ≥0×(ℝ×(ℝ≥0→ℝ)) → ℝ) (L R : E → ℝ≥0×(ℝ×(ℝ≥0→ℝ)) → ℝ≥0∞)
    (hmB : ∀ j, Measurable (B j)) (hmL : ∀ j, Measurable (L j)) (hmR : ∀ j, Measurable (R j))
    (hBR : ∀ (j : E) (u : ℝ) (Y : ℝ≥0→ℝ), Y 0 = 0 → IsCadlag Y →
        (0 < b j ∨ b j = 0 ∧ LocallyBoundedVariationOn Y univ) → ∀ T > (0:ℝ≥0),
        let y (s : ℝ) := if s < 0 then 0 else u+Y s.toNNReal
        let l (s : ℝ≥0) := if 0 < b j then Lst y (b j) (s : ℝ)
          else (variationOnFromTo Y univ 0 s+Y s)/2+max u 0
        let r (s : ℝ≥0) := if 0 < b j then Rst y (b j) (s : ℝ)
          else (variationOnFromTo Y univ 0 s-Y s)/2+max (-u) 0
        B j (T,u,Y) = u+Y T-leftLim (fun s : ℝ => l s.toNNReal) (T:ℝ)+leftLim (fun s : ℝ => r s.toNNReal) (T:ℝ) ∧
        L j (T,u,Y) = (∫⁻ s in Ico (0:ℝ) (T:ℝ), ENNReal.ofReal (Real.exp (-S.q j*s)) ∂pathMeasure l) ∧
        R j (T,u,Y) = (∫⁻ s in Ico (0:ℝ) (T:ℝ), ENNReal.ofReal (Real.exp (-S.q j*s)) ∂pathMeasure r)) :
    let Tlaw := (expMeasure (exitRate S i)).map Real.toNNReal
    let Dlaw := (S.Psingle i).map (fun ω t => (S.single i).X t ω)
    let μ (j : E) := ((ENNReal.ofReal (S.rate i j / exitRate S i)) • Tlaw).prod (Dlaw.prod (S.jumpLaw i j))
    let w (a : ℝ≥0×(ℝ≥0→ℝ)×ℝ) := ENNReal.ofReal (Real.exp (-S.q i*(a.1:ℝ)))
    let y (a : ℝ≥0×(ℝ≥0→ℝ)×ℝ) := B i (a.1,x,a.2.1)+a.2.2
    let V (j : E) (u : ℝ) := switchBarrier S j b u
    (switchNPV S i (V i x).L =
      (∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
        ((∫⁻ a,L i (a.1,x,a.2.1) ∂μ j) + (∫⁻ a,w a*switchNPV S j (V j (y a)).L ∂μ j)))) ∧
    (switchNPV S i (V i x).R =
      (∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
        ((∫⁻ a,R i (a.1,x,a.2.1) ∂μ j) + (∫⁻ a,w a*switchNPV S j (V j (y a)).R ∂μ j)))) ∧
    ∀ j, Measurable (fun u => switchNPV S j (V j u).L) ∧
      Measurable (fun u => switchNPV S j (V j u).R) := by sorry
