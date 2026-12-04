-- Prove2me | Theorems.hex_9e.hex_35.Thm_GlobalTheory_PELU_Retype_apply_eq_mulVec
-- name    : GlobalTheory.PELU.Retype.apply_eq_mulVec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:31:00.917522+00:00
-- url     : https://prove2.me/theorems/9e35c493-76e7-5cfa-a90f-9748cf7de568
-- title:
--   Retype: apply eq mul Vec
-- statement:
--   The Retype construction uses the apply eq mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicLatticeFamilyRetypePeriodType.lean#L93-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicLatticeFamilyRetypePeriodType.lean#L93-L98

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
variable {O : Type} [Ring O] {bar : O → O} {g r : ℕ}

theorem GlobalTheory.PELU.Retype.apply_eq_mulVec (D : PLat O bar) (e : Module.Basis (Fin r) ℤ D.La) (P : D.La →+ (Fin g → ℂ)) (x : D.La) :
    P x = perM D e P *ᵥ (fun j => ((e.repr x j : ℤ) : ℂ)) := by sorry
