-- Prove2me | Theorems.hex_d5.hex_4a.Thm_GlobalTheory_DerivAtOrigin_series_weightTwo
-- name    : GlobalTheory.DerivAtOrigin.series_weightTwo
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:49:33.324207+00:00
-- url     : https://prove2.me/theorems/d54a435a-c690-5c79-9ea6-37924ea44345
-- title:
--   Deriv At Origin: series weight Two
-- statement:
--   The Deriv At Origin construction uses the series weight Two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmLatticeDerivClassInvarianceOfHecke.lean#L29-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmLatticeDerivClassInvarianceOfHecke.lean#L29-L93

import Mathlib
import Definitions.hex_02.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DTermOrigin
import Definitions.hex_d3.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableRisingS
import Definitions.hex_57.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemIntegersOfMemHatO
import Definitions.hex_3d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomothetyLatSum
import Definitions.hex_86.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticePrincMulUnit
import Definitions.hex_bd.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualFormExistsUnique
import Definitions.hex_53.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannClEqSum
import Definitions.hex_2d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualFormValueOfValues
import Definitions.hex_57.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualFormBaseOfValue
import Definitions.hex_14.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeformedProductDerivativeTermNormLeUniform
import Definitions.hex_ee.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasFDerivAtDeformedProductDerivativeTerm
import Definitions.hex_73.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeriesDifferentiable
import Definitions.hex_d9.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivFormulaOfSeries
import Definitions.hex_2f.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOnWirtWordMulExpCompStatement
import Definitions.hex_e4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedComplexPartialDerivativeEqWirtingerWordStatement
import Definitions.hex_b0.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEquivCmTypeRealEmbeddingsMaxRealSubfieldStatement
import Definitions.hex_49.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsElementPosImUnderCmTypeStatement
import Definitions.hex_8c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrderLatticeEqSteinitzFormCmStatement
import Definitions.hex_8c.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSumDeformedLatticeEisensteinSummandWeightTwoStatement
import Definitions.hex_96.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasFDerivAtWeightTwoDerivativeEisensteinTermStatement
import Definitions.hex_c2.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightTwoDerivativeEisensteinTermUniformBoundStatement
import Definitions.hex_30.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmLatticeDerivClassInvarianceOfHecke
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization GlobalTheory.WeightTwoSum GlobalTheory.DeformedSum
open scoped ContDiff nonZeroDivisors
open GlobalTheory GlobalTheory.DerivAtOrigin

theorem GlobalTheory.DerivAtOrigin.series_weightTwo : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (I : Type) [Fintype I] [DecidableEq I] (φ : I → E →+* ℂ), IsCMType φ → ∀ (c : Ideal (OF E)) (y : (Af E)ˣ), c ≠ ⊥ → ∀ (σ : ℂ), 0 < σ.re → ∀ (m : I → ℕ) (z : I → ℂ), z ∈ polydisc I → DifferentiableAt ℝ (fun w : I → ℂ => ∑' q : modUnits (lattice c y), eTerm φ m σ w q.1.out) z ∧ ∀ i : I, wirt i false (fun w : I → ℂ => ∑' q : modUnits (lattice c y), eTerm φ m σ w q.1.out) z = ∑' q : modUnits (lattice c y), eTerm φ (m + Pi.single i 1) σ z q.1.out := by sorry
