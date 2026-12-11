-- Prove2me | Theorems.hex_af.hex_7f.Thm_Mata2024_Bridges_switchRestartFullProductLaw
-- name    : Mata2024.Bridges.switchRestartFullProductLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:41:26.282081+00:00
-- url     : https://prove2.me/theorems/af7f7e7b-ae54-5bbd-8653-ead726916ae3
-- title:
--   Switch Restart Full Product Law
-- statement:
--   Switch Restart Full Product Law. Exact supporting result for the fixed-barrier regime-switching restart and discounted continuation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem Mata2024.Bridges.switchRestartFullProductLaw {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S) (i j : E) (hij : i ≠ j) :
    let A := {a : ℕ×E×E // a.2.1 ≠ a.2.2}
    let G (m : ℕ) (ω : Ω) (k : ℕ) := (S.state (m+k+1) ω,S.hold (m+k) ω)
    let D (m : ℕ) (ω : Ω) (a : ℕ×E) := S.driver (a.1+m,a.2) ω
    let M (m : ℕ) (ω : Ω) (a : A) := S.mark (a.val.1+m,a.val.2.1,a.val.2.2) ω
    let R := (S.Pmap i).restrict {ω | S.state 1 ω = j}
    R.map (fun ω => ((S.hold 0 ω,S.driver (0,i) ω,S.mark (0,i,j) ω),
      (G 1 ω,D 1 ω,M 1 ω))) =
      ((R.map (S.hold 0)).prod (((S.Psingle i).map (fun ω t => (S.single i).X t ω)).prod (S.jumpLaw i j))).prod
        ((S.Pmap j).map (fun ω => (G 0 ω,D 0 ω,M 0 ω))) := by sorry
