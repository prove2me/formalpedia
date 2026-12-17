-- Prove2me | Theorems.hex_95.hex_b2.Thm_GlobalTheory_DimEq_isOpen_near
-- name    : GlobalTheory.DimEq.isOpen_near
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:54:07.973743+00:00
-- url     : https://prove2.me/theorems/95b2a712-5ad6-518c-874e-83b618d0990b
-- title:
--   Dim Eq: is Open near
-- statement:
--   The Dim Eq construction uses the is Open near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothBaseDimEqPeriodSpaceDim.lean#L129-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothBaseDimEqPeriodSpaceDim.lean#L129-L142

import Mathlib
import Definitions.hex_4e.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHolPeriods
import Definitions.hex_66.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCountableCharts
import Definitions.hex_18.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexUniformisationsSamePointDifferByIsometryStatement
import Definitions.hex_62.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeOfCountableHolomorphicImagesCoverStatement
import Definitions.hex_b5.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeOfInjOnDifferentiableOnComplexStatement
import Definitions.hex_90.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicMapLiftsLocallyToPeriodFamiliesStatement
import Definitions.hex_db.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothBaseDimEqPeriodSpaceDim
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a0.hex_e3.Thm_GlobalTheory_NearFibreIso_isOpen_near
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open GlobalTheory GlobalTheory.DimEq
variable {O : Type} [Ring O] {bar : O → O} {g : ℕ}

theorem GlobalTheory.DimEq.isOpen_near {D : PLat O bar} {m : ℕ} (B : Set (Fin m → ℂ)) (hB : IsOpen B)
    (f : (Fin m → ℂ) → D.La → (Fin g → ℂ)) (hf : ∀ x, ContinuousOn (fun b => f b x) B) (s : Finset D.La)
    (P₀ : D.La → (Fin g → ℂ)) (ε : ℝ) : IsOpen {b | b ∈ B ∧ ∀ x ∈ s, ‖f b x - P₀ x‖ < ε} := by sorry
