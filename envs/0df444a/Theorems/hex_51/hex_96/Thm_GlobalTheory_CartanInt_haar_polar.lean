-- Prove2me | Theorems.hex_51.hex_96.Thm_GlobalTheory_CartanInt_haar_polar
-- name    : GlobalTheory.CartanInt.haar_polar
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:34:13.007134+00:00
-- url     : https://prove2.me/theorems/51966143-b647-5422-94df-6ef8cf90cac5
-- title:
--   Cartan Int: haar polar
-- statement:
--   The Cartan Int construction uses the haar polar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsInvInvariantOfRight.lean#L89-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsInvInvariantOfRight.lean#L89-L148

import Mathlib
import Definitions.hex_cb.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StarMulOfMemKc
import Definitions.hex_aa.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqIsMulRightInvariant
import Definitions.hex_c1.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtExpTwoAddSmulSinhcAdjoint
import Definitions.hex_a8.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasStrictFDerivAtExpTwoUpperRightBlockElementP
import Definitions.hex_7a.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SinhcAdjointApplyMatrixUpperRightBlockElementP
import Definitions.hex_27.hex_06.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetSinhcAdjointUpperRightCoordEqPolJ
import Definitions.hex_2d.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsContinuousOnPolarLog
import Definitions.hex_53.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobianActionUpperRightBlockExpCoords
import Definitions.hex_98.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MapWithDensityOfJacobianComplexMatrices
import Definitions.hex_e3.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousPolarCoordinatesJacobian
import Definitions.hex_39.hex_13.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsBiinvariantProbabilityOnCompactSubgroup
import Definitions.hex_05.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LintegralHaarEqCompactSubgroupTransversal
import Definitions.hex_cb.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsInvInvariantOfRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU GlobalTheory.IndefiniteRowSideFullHecke.CartanCoshPower Matrix MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.CartanInt
variable {p q : ℕ}

theorem GlobalTheory.CartanInt.haar_polar : ∀ (p q : ℕ) (m : Measure (UpqT p q)), m.IsHaarMeasure → ∃ (c : ℝ) (mK : Measure (UpqT p q)), 0 < c ∧ IsProbabilityMeasure mK ∧ mK (Kc p q)ᶜ = 0 ∧ (∀ k ∈ Kc p q, Measure.map (fun x => k * x) mK = mK) ∧ ∀ f : UpqT p q → ENNReal, Measurable f → ∫⁻ g, f g ∂m = ENNReal.ofReal c * ∫⁻ B : Fin p → Fin q → ℂ, (∫⁻ k, f (k * eP B) ∂mK) * ENNReal.ofReal (polJ (pY B)) := by sorry
