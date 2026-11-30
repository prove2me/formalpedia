-- Prove2me | Theorems.hex_cf.hex_b6.Thm_P2M_GroundTheory_Heights__Theta_integral_comp_mulVec_030673695941
-- name    : P2M_GroundTheory_Heights__Theta_integral_comp_mulVec_030673695941
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T17:48:44.464343+00:00
-- url     : https://prove2.me/theorems/cfb68d76-3cf3-5a24-b2ba-35829de1ab22
-- title:
--   P2 M Ground Theory Heights  Theta integral comp mul Vec 030673695941: P2 M Ground Theory Heights  Theta integral comp mul Vec 030673695941
-- statement:
--   The P2 M Ground Theory Heights  Theta integral comp mul Vec 030673695941 construction uses the P2 M Ground Theory Heights  Theta integral comp mul Vec 030673695941 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/WeilNonarchProps.lean#L50-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/WeilNonarchProps.lean#L50-L61

import Mathlib
import Definitions.hex_23.hex_a3.Def_GroundTheory_HeightsAndTheta_Theta_WeilNonarch
import Definitions.hex_1e.hex_f6.Def_GroundTheory_LocalFields_LocalZeta
import Definitions.hex_d3.hex_b1.Def_GroundTheory_HeightsAndTheta_Theta_WeilNonarchProps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.LocalField ValuativeRel MeasureTheory Measure Topology Filter Matrix
open scoped WithZero NNReal ENNReal Pointwise ComplexConjugate
set_option linter.unusedSectionVars false
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable [MeasurableSpace F] [BorelSpace F] {ψ : AddChar F Circle}

theorem P2M_GroundTheory_Heights__Theta_integral_comp_mulVec_030673695941 {P : Matrix ι ι F} (hP : P.det ≠ 0) (g : (ι → F) → ℂ) :
    ∫ x, g (P *ᵥ x) ∂selfDualPi ι ψ =
      (((modulus P.det)⁻¹ : ℝ≥0) : ℝ) * ∫ x, g x ∂selfDualPi ι ψ := by sorry

alias «GroundTheory».«Heights₂».«Theta».«integral_comp_mulVec» := P2M_GroundTheory_Heights__Theta_integral_comp_mulVec_030673695941
