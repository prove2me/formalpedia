-- Prove2me | Theorems.hex_c1.hex_3e.Thm_GlobalTheory_HermFrame_extTrace_comp_holo
-- name    : GlobalTheory.HermFrame.extTrace_comp_holo
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:53:59.265363+00:00
-- url     : https://prove2.me/theorems/c13e23f7-06d2-547e-bc80-f26d5ee24697
-- title:
--   Herm Frame: ext Trace comp holo
-- statement:
--   The Herm Frame construction uses the ext Trace comp holo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DiagValExtTraceNonneg.lean#L150-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DiagValExtTraceNonneg.lean#L150-L157

import Mathlib
import Definitions.hex_2b.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernIntegralEqDegree
import Definitions.hex_4a.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsIsoGenResMapSmulHom
import Definitions.hex_35.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagValExtTraceNonneg
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame
open GlobalTheory.LB (resG_resG resG_self toMod)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
open GlobalTheory.QCoh (pullbackSections)
open GlobalTheory.VBExt (AdaptedChart)
open ReciprocityTheory.L2DbarEstimates (V)
open MeasureTheory
open scoped ContDiff ComplexOrder ENNReal
open GlobalTheory
open GlobalTheory.HermFrame
variable {m l n n' : Type} [Fintype m] [Fintype l] [Fintype n] [Fintype n'] [DecidableEq m]
  [DecidableEq l]
variable (A₁ : Matrix m m ℂ) (B : Matrix m l ℂ) (A₂ : Matrix l l ℂ) (H : Matrix (m ⊕ l) (m ⊕ l) ℂ)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {K : E → Matrix (m ⊕ l) (m ⊕ l) ℂ} {z : E}

theorem GlobalTheory.HermFrame.extTrace_comp_holo {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] [NormedSpace ℝ E']
    [IsScalarTower ℝ ℂ E'] {φ : E' → E} {w : E'} (h : MContDiffAt 1 K (φ w))
    (hp : ∀ᶠ x in 𝓝 (φ w), (K x).PosDef) (hφ : ContDiffAt ℂ 1 φ w) (ξ η : E') :
    extTrace (fun x => K (φ x)) w ξ η = extTrace K (φ w) (fderiv ℂ φ w ξ) (fderiv ℂ φ w η) := by sorry
