-- Prove2me | Theorems.hex_49.hex_bd.Thm_GlobalTheory_PDForm_divPowerCompatOneFormDerivative_smul_eq_wedge_add
-- name    : GlobalTheory.PDForm.divPowerCompatOneFormDerivative_smul_eq_wedge_add
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T08:44:47.841294+00:00
-- url     : https://prove2.me/theorems/49bda46c-582a-550d-80f0-4c2d4ee31d35
-- title:
--   PDForm: div Power Compat One Form Derivative smul eq wedge add
-- statement:
--   The PDForm construction uses the div Power Compat One Form Derivative smul eq wedge add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComparisonRelationsRespectCup.lean#L63-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComparisonRelationsRespectCup.lean#L63-L66

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_5c.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComparisonRelationsRespectCup
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
open GlobalTheory GlobalTheory.PDForm
variable {R : Type} [CommRing R] {B : Type} [CommRing B] [Algebra R B] {J : Ideal B} (δ : DividedPowers J)

theorem GlobalTheory.PDForm.divPowerCompatOneFormDerivative_smul_eq_wedge_add (b : B) (x : K1 R δ) : kd1 R δ (b • x) = kwedge R δ (kd0 R δ b) x + b • kd1 R δ x := by sorry
