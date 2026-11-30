-- Prove2me | Theorems.hex_4e.hex_b4.Thm_GlobalTheory_SteinitzOrder_isFractional_latB
-- name    : GlobalTheory.SteinitzOrder.isFractional_latB
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:11:13.135751+00:00
-- url     : https://prove2.me/theorems/4eb42368-a019-50b0-8e0b-9f08ec8bd60b
-- title:
--   Steinitz Order: is Fractional lat B
-- statement:
--   The Steinitz Order construction uses the is Fractional lat B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrderLatticeEqSteinitzFormCm.lean#L103-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrderLatticeEqSteinitzFormCm.lean#L103-L124

import Mathlib
import Definitions.hex_d3.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableRisingS
import Definitions.hex_57.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemIntegersOfMemHatO
import Definitions.hex_5b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteRingClassGroupOfConductorNeZero
import Definitions.hex_9e.hex_b1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdicCompactDensity_ExistsNatLocal
import Definitions.hex_f5.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrderLatticeEqSteinitzFormCm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.SteinitzOrder
variable {E : Type} [Field E] [NumberField E]
variable [IsCMField E]
local notation "𝔽" => maximalRealSubfield E
local notation "cc" => IsCMField.complexConj E

theorem GlobalTheory.SteinitzOrder.isFractional_latB (c : Ideal (OF E)) (y : (Af E)ˣ) {θ : E} (hθ : θ ∉ 𝔽) :
    IsFractional (OF E)⁰ (latB c y θ) := by sorry
