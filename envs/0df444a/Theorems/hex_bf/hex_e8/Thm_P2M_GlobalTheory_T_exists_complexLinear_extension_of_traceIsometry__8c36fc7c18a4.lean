-- Prove2me | Theorems.hex_bf.hex_e8.Thm_P2M_GlobalTheory_T_exists_complexLinear_extension_of_traceIsometry__8c36fc7c18a4
-- name    : P2M_GlobalTheory_T_exists_complexLinear_extension_of_traceIsometry__8c36fc7c18a4
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:14:38.076641+00:00
-- url     : https://prove2.me/theorems/bfe8ee3e-4269-537e-87c4-438bf0caa7f6
-- title:
--   P2 M Global Theory T exists complex Linear extension of trace Isometry  8c36fc7c18a4: P2 M Global Theory T exists complex Linear extension of trace Isometry  8c36fc7c18a4
-- statement:
--   The P2 M Global Theory T exists complex Linear extension of trace Isometry  8c36fc7c18a4 construction uses the P2 M Global Theory T exists complex Linear extension of trace Isometry  8c36fc7c18a4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsComplexLinearExtensionOfTraceIsometryStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsComplexLinearExtensionOfTraceIsometryStatement.lean#L8-L9

import Mathlib
import Definitions.hex_11.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsComplexLinearExtensionOfTraceIsometry
import Mathlib
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_eb.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsComplexLinearExtensionOfTraceIsometryStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Ker Matrix
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_complexLinear_extension_of_traceIsometry__8c36fc7c18a4 : ∀ (K E : Type) [Field K] [Field E] [Algebra K E] (cj : E → E) (ι : Type) [Fintype ι] (φ : E →+* ℂ) (emb : ι → E →+* ℂ), (∀ y, φ (cj y) = starRingEnd ℂ (φ y)) → (∀ τ y, emb τ (cj y) = starRingEnd ℂ (emb τ y)) → (∀ τ (x : K), emb τ (algebraMap K E x) = φ (algebraMap K E x)) → (∀ y, ∑ τ, emb τ y = φ (algebraMap K E (Algebra.trace K E y))) → ∀ γ : IsoKG K E cj ι, ∃ gC : (Fin 4 × ι → ℂ) ≃ₗ[ℂ] (Fin 4 × ι → ℂ), ∀ x : Fin 4 → E, gC (fun w => emb w.2 (x w.1)) = fun w => φ (algebraMap K E (γ.g x w)) := by sorry

alias «GlobalTheory».«T».«exists_complexLinear_extension_of_traceIsometry'» := P2M_GlobalTheory_T_exists_complexLinear_extension_of_traceIsometry__8c36fc7c18a4
