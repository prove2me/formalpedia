-- Prove2me | Theorems.hex_92.hex_0a.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_towerIso
-- name    : UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.towerIso
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:28:31.731516+00:00
-- url     : https://prove2.me/theorems/920a017e-c7f4-45b9-810e-b09213a68603
-- title:
--   Annihilator Quotient Finite: tower Iso
-- statement:
--   The Annihilator Quotient Finite construction uses the tower Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/OrdBasic.lean#L425-L452
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/OrdBasic.lean#L425-L452

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_IsOrdProjZeroOfIsNilpotent
import Definitions.hex_31.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_OrdBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite TensorProduct

theorem UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.towerIso :
    ∀ {R : Type*} [CommRing R] {P : ℕ → Type*} [∀ b, AddCommGroup (P b)] [∀ b, Module R (P b)] {I : ℕ → Ideal R}, IsTowerComplete I → ∀ (t : ∀ b, P (b + 1) →ₗ[R] P b) {s : ℕ} (φ : ∀ b, (Fin s → R) →ₗ[R] P b) (h : ∀ b x, t b (φ (b + 1) x) = φ b x), (∀ b, Function.Surjective (φ b)) → (∀ b, LinearMap.ker (φ b) = I b • ⊤) → Function.Bijective (towerLift t φ h) := by sorry
