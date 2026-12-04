-- Prove2me | Theorems.hex_84.hex_b5.Thm_GlobalTheory_PELU_Retype_restr_mul
-- name    : GlobalTheory.PELU.Retype.restr_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T04:46:21.01051+00:00
-- url     : https://prove2.me/theorems/84b5ae49-64ca-5eaa-a7fa-8b2205188925
-- title:
--   Retype: restr mul
-- statement:
--   The Retype construction uses the restr mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicLatticeFamilyRetypePeriodType.lean#L76-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicLatticeFamilyRetypePeriodType.lean#L76-L79

import Mathlib
import Definitions.hex_4e.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHolPeriods
import Definitions.hex_fb.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicFamilyConjConstantStatement
import Definitions.hex_a6.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSemisimpleRingOfPosFormAdjointClosedStatement
import Definitions.hex_a3.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramRePosDefAdjointPeriodStatement
import Definitions.hex_70.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicLatticeFamilyRetypePeriodType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.PELU GlobalTheory.PELU.Retype
variable {g r : ℕ}

theorem GlobalTheory.PELU.Retype.restr_mul (V : Matrix (Fin g) (Fin r) ℂ) (R : Matrix (Fin r) (Fin g) ℂ) (S : Subalgebra ℂ (Matrix (Fin r) (Fin r) ℂ))
    (hVR : V * R = 1) (hS : ∀ s ∈ S, ∃ M : Matrix (Fin g) (Fin g) ℂ, V * s = M * V) (s : S) :
    restr V R S hVR hS s * V = V * (s : Matrix (Fin r) (Fin r) ℂ) := by sorry
