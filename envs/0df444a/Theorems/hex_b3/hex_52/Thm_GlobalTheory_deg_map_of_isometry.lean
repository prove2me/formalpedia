-- Prove2me | Theorems.hex_b3.hex_52.Thm_GlobalTheory_deg_map_of_isometry
-- name    : GlobalTheory.deg_map_of_isometry
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:46:19.731479+00:00
-- url     : https://prove2.me/theorems/b352c6fb-b807-5b37-a58a-35e075d54f9e
-- title:
--   Global Theory: deg map of isometry
-- statement:
--   The Global Theory construction uses the deg map of isometry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegreeIsometricEmbeddingEq.lean#L17-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegreeIsometricEmbeddingEq.lean#L17-L45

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
import Definitions.hex_06.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeIsometricEmbeddingEq
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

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
open GlobalTheory

theorem GlobalTheory.deg_map_of_isometry (K : Type) [Field K] [NumberField K] (n m : ℕ) (hW : HermFam K (Fin n → K))
    (h : HermFam K (Fin m → K)) (α : (Fin n → K) →ₗ[K] (Fin m → K)) (hα : Function.Injective α)
    (hiso : ∀ σ y z, hW.form σ y z = h.form σ (α y) (α z)) (E : Submodule (𝓞 K) (Fin n → K))
    (hE : E.FG) : deg hW E = deg h (E.map (α.restrictScalars (𝓞 K))) := by sorry
