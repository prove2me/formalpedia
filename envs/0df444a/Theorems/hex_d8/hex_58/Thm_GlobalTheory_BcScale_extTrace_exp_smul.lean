-- Prove2me | Theorems.hex_d8.hex_58.Thm_GlobalTheory_BcScale_extTrace_exp_smul
-- name    : GlobalTheory.BcScale.extTrace_exp_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T19:29:35.250785+00:00
-- url     : https://prove2.me/theorems/d858b8b6-8ce8-5366-ac07-50fef0e1c3f0
-- title:
--   Bc Scale: ext Trace exp smul
-- statement:
--   The Bc Scale construction uses the ext Trace exp smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBcInvariantUnderScaling.lean#L20-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBcInvariantUnderScaling.lean#L20-L35

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_e1.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticFunctionalQuadraticRelations
import Definitions.hex_ce.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedMetricPullbackIsometric
import Definitions.hex_09.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetMetricShortExactIsometric
import Definitions.hex_1b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBcInvariantUnderScaling
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ArInt GlobalTheory.TorsionForm GlobalTheory.ThetaRR
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt stdLat symMat tauU siegel symPart ChernIsFlat IsMetric InducesPolarisation cov)
open ReciprocityTheory.L2DbarEstimates (V)
open Filter Topology
open scoped ContDiff
open GlobalTheory.HermFrame GlobalTheory.VB
open scoped ComplexOrder
open GlobalTheory GlobalTheory.BcScale

theorem GlobalTheory.BcScale.extTrace_exp_smul {m l : Type} [Fintype m] [Fintype l] [DecidableEq m] [DecidableEq l]
    {D : ℕ} {K : V D → Matrix (m ⊕ l) (m ⊕ l) ℂ} {z : V D} (h : MContDiffAt 1 K z)
    (hp : ∀ᶠ x in 𝓝 z, (K x).PosDef) (s : ℝ) :
    extTrace (fun x => (Real.exp s : ℂ) • K x) z = extTrace K z := by sorry
