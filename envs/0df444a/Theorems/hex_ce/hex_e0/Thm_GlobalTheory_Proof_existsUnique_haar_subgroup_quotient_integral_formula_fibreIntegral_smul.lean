-- Prove2me | Theorems.hex_ce.hex_e0.Thm_GlobalTheory_Proof_existsUnique_haar_subgroup_quotient_integral_formula_fibreIntegral_smul
-- name    : GlobalTheory.Proof.existsUnique_haar_subgroup_quotient_integral_formula.fibreIntegral_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:08:18.983804+00:00
-- url     : https://prove2.me/theorems/cee0792f-838a-4b58-9fc3-69f2ed8c5b8e
-- title:
--   exists Unique haar subgroup quotient integral formula: fibre Integral smul
-- statement:
--   The exists Unique haar subgroup quotient integral formula construction uses the fibre Integral smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsUniqueHaarSubgroupQuotientIntegralFormula.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsUniqueHaarSubgroupQuotientIntegralFormula.lean#L14-L20

import Mathlib
import Definitions.hex_1f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InvariantRadonFibre
import Definitions.hex_84.hex_86.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUniqueHaarOfInvariantRadonOnCosetsStatement
import Definitions.hex_2e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUniqueHaarSubgroupQuotientIntegralFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre
open scoped ENNReal NNReal
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.existsUnique_haar_subgroup_quotient_integral_formula
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] (H : Subgroup G)

theorem GlobalTheory.Proof.existsUnique_haar_subgroup_quotient_integral_formula.fibreIntegral_smul (c : ℝ≥0) (ν : Measure H) [ν.IsMulLeftInvariant]
    [(c • ν).IsMulLeftInvariant] (f : G → ℝ≥0∞) :
    fibreIntegral H (c • ν) f = fun q => (c : ℝ≥0∞) * fibreIntegral H ν f q := by sorry
