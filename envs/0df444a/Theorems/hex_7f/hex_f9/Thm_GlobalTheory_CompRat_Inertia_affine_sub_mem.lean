-- Prove2me | Theorems.hex_7f.hex_f9.Thm_GlobalTheory_CompRat_Inertia_affine_sub_mem
-- name    : GlobalTheory.CompRat.Inertia.affine_sub_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:14:00.882754+00:00
-- url     : https://prove2.me/theorems/7ff9edfd-ac96-5dee-af68-48264aa8103f
-- title:
--   Inertia: affine sub mem
-- statement:
--   The Inertia construction uses the affine sub mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FixesCurveMulCoprime.lean#L14-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FixesCurveMulCoprime.lean#L14-L26

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_d3.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsGrpPullbackOfLattice
import Definitions.hex_af.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRingEquiv
import Definitions.hex_52.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixesCurveMulCoprime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompRat PeriodPair
open GlobalTheory GlobalTheory.CompRat GlobalTheory.CompRat.Inertia
open GlobalTheory.CompRat.Weber

theorem GlobalTheory.CompRat.Inertia.affine_sub_mem (A : ValuationSubring ℂ) {a b x₁ x₂ y : ℂ} (m₁ : x₁ ∈ A) (my : y ∈ A)
    (h : x₁ - x₂ ∉ A.nonunits) (h₁ : a * x₁ + b - x₁ ∈ A.nonunits) (h₂ : a * x₂ + b - x₂ ∈ A.nonunits) :
    a * y + b - y ∈ A.nonunits := by sorry
