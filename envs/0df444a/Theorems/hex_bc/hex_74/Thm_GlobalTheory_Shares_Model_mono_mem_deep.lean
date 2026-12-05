-- Prove2me | Theorems.hex_bc.hex_74.Thm_GlobalTheory_Shares_Model_mono_mem_deep
-- name    : GlobalTheory.Shares.Model.mono_mem_deep
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T20:26:18.525964+00:00
-- url     : https://prove2.me/theorems/bc744038-7040-50a2-9bde-fba3540e3387
-- title:
--   Model: mono mem deep
-- statement:
--   The Model construction uses the mono mem deep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaValues/ArchAtEmptyOfRhoZero.lean#L165-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaValues/ArchAtEmptyOfRhoZero.lean#L165-L179

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_7f.hex_4f.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_NotJInjRdOfConst
import Definitions.hex_4d.hex_15.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspMulOf
import Definitions.hex_b8.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFormDegreeLeHilbertDegreeEvalNeZero
import Definitions.hex_3f.hex_44.Def_Development_AbelianVarietyTheory_Counterexamples_UpperHalfSurvey_SumPnormMonAll
import Definitions.hex_7c.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ArchAtEmptyOfRhoZero
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Shares GlobalTheory.Shares.Model
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.RunIn
open MvPolynomial
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} (R : Rdg X)
  (φ : MvPolynomial (Fin (WeightFamilies.dimY D j + 1)) ℂ →ₐ[ℂ] (R.Y → ℂ))
  (hsp : ∀ u : WeightFamilies.Wt D j, R.sp u Set.univ = (homogeneousSubmodule _ ℂ (u.n / 2)).map φ.toLinearMap)
  {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL) (t : Idx D j N → ℂ)
  (hs : ∀ i, R.s w t i = φ (MvPolynomial.X i))
include hs hsp

theorem GlobalTheory.Shares.Model.mono_mem_deep (u : WeightFamilies.Wt D j) (a : ℕ) (β : Fin (WeightFamilies.dimY D j + 1) →₀ ℕ) (c : ℂ)
    (hd : β.degree = u.n / 2 + a) (ha : a ≤ tl β) : φ (monomial β c) ∈ R.deep w t u a := by sorry
