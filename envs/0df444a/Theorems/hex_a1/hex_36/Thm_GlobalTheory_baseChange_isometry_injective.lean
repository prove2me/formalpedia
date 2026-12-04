-- Prove2me | Theorems.hex_a1.hex_36.Thm_GlobalTheory_baseChange_isometry_injective
-- name    : GlobalTheory.baseChange_isometry_injective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:51:33.545326+00:00
-- url     : https://prove2.me/theorems/a13695c9-bc28-5b44-9f9d-eadd6e81d599
-- title:
--   Global Theory: base Change isometry injective
-- statement:
--   The Global Theory construction uses the base Change isometry injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseChangeIsometricEmbedding.lean#L71-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseChangeIsometricEmbedding.lean#L71-L103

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
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open GlobalTheory.BCIso

theorem GlobalTheory.baseChange_isometry_injective : ∀ (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K'] (n m : ℕ) (α : (Fin n → K) →ₗ[K] (Fin m → K)) (h : HermFam K (Fin m → K)) (hW : HermFam K (Fin n → K)) (h' : HermFam K' (Fin m → K')) (hW' : HermFam K' (Fin n → K')), (∀ σ y z, hW.form σ y z = h.form σ (α y) (α z)) → IsBC h h' → IsBC hW hW' → ∃ β : (Fin n → K') →ₗ[K'] (Fin m → K'), Function.Injective β ∧ (∀ σ y z, h'.form σ (β y) (β z) = hW'.form σ y z) ∧ ∀ y : Fin n → K, β (fun i => algebraMap K K' (y i)) = fun j => algebraMap K K' (α y j) := by sorry
