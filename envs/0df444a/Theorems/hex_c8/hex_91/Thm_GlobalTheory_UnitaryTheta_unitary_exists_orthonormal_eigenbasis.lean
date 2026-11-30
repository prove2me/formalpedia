-- Prove2me | Theorems.hex_c8.hex_91.Thm_GlobalTheory_UnitaryTheta_unitary_exists_orthonormal_eigenbasis
-- name    : GlobalTheory.UnitaryTheta.unitary_exists_orthonormal_eigenbasis
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:45:13.125589+00:00
-- url     : https://prove2.me/theorems/c891cce4-0275-5383-b56d-079af0dd322d
-- title:
--   Unitary Theta: unitary exists orthonormal eigenbasis
-- statement:
--   The Unitary Theta construction uses the unitary exists orthonormal eigenbasis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsOrthonormalBasisEigenOfInnerMap.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsOrthonormalBasisEigenOfInnerMap.lean#L24-L29

import Mathlib
import Definitions.hex_08.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsPosHermFormV
import Definitions.hex_8c.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IntMIffInt
import Definitions.hex_e3.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsOrthonormalEigenbasis
import Definitions.hex_52.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsOrthonormalBasisEigenOfInnerMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex MeasureTheory GlobalTheory.UnitaryTheta
open scoped BigOperators ComplexConjugate Real Classical
noncomputable section
open GlobalTheory GlobalTheory.UnitaryTheta

theorem GlobalTheory.UnitaryTheta.unitary_exists_orthonormal_eigenbasis :
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] (H : Sesq V), IsPosHerm H →
      ∀ a : V ≃ₗ[ℂ] V, (∀ z w, H (a z) (a w) = H z w) →
        ∃ (n : ℕ) (e : Module.Basis (Fin n) ℂ V) (l : Fin n → ℂ),
          (∀ i j, H (e i) (e j) = if i = j then 1 else 0) ∧ ∀ i, ‖l i‖ = 1 ∧ a (e i) = l i • e i := by sorry
