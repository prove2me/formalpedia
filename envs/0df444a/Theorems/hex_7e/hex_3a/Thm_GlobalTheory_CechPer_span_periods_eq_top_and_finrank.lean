-- Prove2me | Theorems.hex_7e.hex_3a.Thm_GlobalTheory_CechPer_span_periods_eq_top_and_finrank
-- name    : GlobalTheory.CechPer.span_periods_eq_top_and_finrank
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:22:32.940242+00:00
-- url     : https://prove2.me/theorems/7e3ade88-c137-5a0b-9d30-757c923b2b95
-- title:
--   Cech Per: span periods eq top and finrank
-- statement:
--   The Cech Per construction uses the span periods eq top and finrank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodMapSpanTopAndFinrankFromCechPeriods.lean#L16-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodMapSpanTopAndFinrankFromCechPeriods.lean#L16-L29

import Mathlib
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
import Definitions.hex_1a.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisOfDiscreteOfSpanEqTopComplexPi
import Definitions.hex_ca.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineCechDeRhamComparisonBijectiveComplexAStatement
import Definitions.hex_ce.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeEvaluationSpanDualFinrankStatement
import Definitions.hex_fe.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechDeRhamClassEqZeroOfPeriodsZeroStatement
import Definitions.hex_8a.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemPrimitiveDeRhamCohomologyOfAdditivePeriodsStatement
import Definitions.hex_fc.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectivePeriodMapAbelianVarietyLatticeStatement
import Definitions.hex_03.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPerUniqueStatement
import Definitions.hex_09.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapSpanTopAndFinrankFromCechPeriods
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CechPer

theorem GlobalTheory.CechPer.span_periods_eq_top_and_finrank : ∀ (A : Over (Sp ℂ)) [GrpObj A] (g : ℕ) (L : LB A.left) (u : HolUnif A L g), IsAbelianScheme A → ∀ P : u.Λ →+ HdR A, (∀ c : primDR A, IsPer u.ex u.Λ (cmp1 (str A) c.1) fun l => P l c) → Submodule.span ℂ (Set.range P) = ⊤ ∧ Module.finrank ℂ (HdR A) = 2 * g := by sorry
