-- Prove2me | Theorems.hex_c4.hex_2b.Thm_GlobalTheory_BCIso_form_sum_right
-- name    : GlobalTheory.BCIso.form_sum_right
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:40:20.757189+00:00
-- url     : https://prove2.me/theorems/c42b1a09-83bf-52e0-ab11-781ac4be6ed5
-- title:
--   BCIso: form sum right
-- statement:
--   The BCIso construction uses the form sum right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseChangeIsometricEmbedding.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseChangeIsometricEmbedding.lean#L24-L26

import Mathlib
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_87.hex_08.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConjInvIff_a2aa89bece1d147f
import Definitions.hex_dc.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogHeightBoundFromInequalityStatement
import Definitions.hex_ff.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeBaseChangeStatement
import Definitions.hex_bb.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiFibrationLieLatticeFullStatement
import Definitions.hex_db.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetSlopeDegreeInequalityStatement
import Definitions.hex_60.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_PosSemidefOfForallCombination
import Definitions.hex_59.hex_09.Def_ReciprocityTheory_GeometryOfNumbers_MatrixArithmetic_WeakMatSt
import Definitions.hex_ec.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeIsometricEmbedding
import Theorems.hex_c0.hex_d4.Thm_GlobalTheory_CM_LieMetric_form_sum_right
import Theorems.hex_43.hex_0b.Thm_GlobalTheory_LatExt_form_sum_right
import Theorems.hex_c0.hex_59.Thm_ReciprocityTheory_GeometryOfNumbersTheory_HermFam_form_sum_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LieHt
open scoped ComplexOrder
open GlobalTheory GlobalTheory.BCIso
variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] (h : HermFam K V)

theorem GlobalTheory.BCIso.form_sum_right (σ : K →+* ℂ) (x : V) {ι : Type*} (s : Finset ι) (f : ι → V) :
    h.form σ x (∑ i ∈ s, f i) = ∑ i ∈ s, h.form σ x (f i) := by sorry
