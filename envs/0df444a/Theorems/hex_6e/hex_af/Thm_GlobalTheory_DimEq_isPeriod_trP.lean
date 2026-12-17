-- Prove2me | Theorems.hex_6e.hex_af.Thm_GlobalTheory_DimEq_isPeriod_trP
-- name    : GlobalTheory.DimEq.isPeriod_trP
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:03:09.535741+00:00
-- url     : https://prove2.me/theorems/6eaf54af-6b36-51cb-9d24-a59805709fdb
-- title:
--   Dim Eq: is Period tr P
-- statement:
--   The Dim Eq construction uses the is Period tr P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothBaseDimEqPeriodSpaceDim.lean#L62-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothBaseDimEqPeriodSpaceDim.lean#L62-L127

import Mathlib
import Definitions.hex_4e.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHolPeriods
import Definitions.hex_66.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCountableCharts
import Definitions.hex_18.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexUniformisationsSamePointDifferByIsometryStatement
import Definitions.hex_62.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeOfCountableHolomorphicImagesCoverStatement
import Definitions.hex_b5.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeOfInjOnDifferentiableOnComplexStatement
import Definitions.hex_90.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicMapLiftsLocallyToPeriodFamiliesStatement
import Definitions.hex_db.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothBaseDimEqPeriodSpaceDim
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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

theorem GlobalTheory.DimEq.isPeriod_trP {ρ : O →+* Matrix (Fin g) (Fin g) ℂ} {D D'' : PLat O bar} {P : D''.La →+ (Fin g → ℂ)}
    (hP : IsPeriod D'' ρ P) (w : D.La ≃ₗ[O] D''.La) (hw : IsIsom D D'' w) (M : Matrix (Fin g) (Fin g) ℂ)
    (hM : IsUnit M.det) (hMc : ∀ a, M * ρ a = ρ a * M) : IsPeriod D ρ (trP M P w) := by sorry
