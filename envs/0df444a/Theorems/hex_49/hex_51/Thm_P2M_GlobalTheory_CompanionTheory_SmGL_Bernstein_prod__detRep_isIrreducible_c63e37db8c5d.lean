-- Prove2me | Theorems.hex_49.hex_51.Thm_P2M_GlobalTheory_CompanionTheory_SmGL_Bernstein_prod__detRep_isIrreducible_c63e37db8c5d
-- name    : P2M_GlobalTheory_CompanionTheory_SmGL_Bernstein_prod__detRep_isIrreducible_c63e37db8c5d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T17:02:45.388298+00:00
-- url     : https://prove2.me/theorems/49516aad-56f9-5b0d-8a4b-1a98b355e24e
-- title:
--   P2 M Global Theory Companion Theory Sm GL Bernstein prod  det Rep is Irreducible c63e37db8c5d: P2 M Global Theory Companion Theory Sm GL Bernstein prod  det Rep is Irreducible c63e37db8c5d
-- statement:
--   The P2 M Global Theory Companion Theory Sm GL Bernstein prod  det Rep is Irreducible c63e37db8c5d construction uses the P2 M Global Theory Companion Theory Sm GL Bernstein prod  det Rep is Irreducible c63e37db8c5d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Imports.lean#L16-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Imports.lean#L16-L37

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_58.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsAdmissibleDegenerate
import Definitions.hex_66.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactOpenSubgroupsBasis
import Definitions.hex_43.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitarisableDegenerateSeries
import Definitions.hex_87.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NontrivialSubrepresentation
import Definitions.hex_19.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdmissibleUnitarySemisimpleStatement
import Definitions.hex_2c.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetInducedTwoCharactersStatement
import Definitions.hex_bb.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedTwoCharactersNotScalarStatement
import Definitions.hex_39.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Imports
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SmGL GlobalTheory.CompanionTheory.SmGL.Bernstein

theorem P2M_GlobalTheory_CompanionTheory_SmGL_Bernstein_prod__detRep_isIrreducible_c63e37db8c5d :
    (∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k],
      JacquetOfInducedFiltration k) →
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
      (a b : ℕ) (χ₁ χ₂ : kˣ →* ℂˣ), IsSmoothChar χ₁ → IsSmoothChar χ₂ → IsUnitaryChar χ₁ →
      IsUnitaryChar χ₂ → (a ≠ b ∨ χ₁ ≠ χ₂) →
      (prod₂ (detRep (Fin a) χ₁) (detRep (Fin b) χ₂)).IsIrreducible := by sorry

alias «GlobalTheory».«CompanionTheory».«SmGL».«Bernstein».«prod₂_detRep_isIrreducible» := P2M_GlobalTheory_CompanionTheory_SmGL_Bernstein_prod__detRep_isIrreducible_c63e37db8c5d
