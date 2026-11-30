-- Prove2me | Theorems.hex_83.hex_95.Thm_GlobalTheory_HL_unistab_iff
-- name    : GlobalTheory.HL.unistab_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T08:46:19.198008+00:00
-- url     : https://prove2.me/theorems/839575dd-5389-560b-93d7-02b61e262a79
-- title:
--   HL: unistab iff
-- statement:
--   The HL construction uses the unistab iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MemStabilizerSpanIffUnitriangularIntegral.lean#L25-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MemStabilizerSpanIffUnitriangularIntegral.lean#L25-L77

import Mathlib
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_59.hex_23.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermLat
import Definitions.hex_73.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemStabilizerSpanIffUnitriangularIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S.Loc GlobalTheory.HL
open scoped Pointwise
open GlobalTheory GlobalTheory.HL

theorem GlobalTheory.HL.unistab_iff : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] (L : LocE F E) {N m : ℕ} (v : Fin m → Fin N → E), LinearIndependent E v → ∀ (g : (Fin N → E) ≃ₗ[E] (Fin N → E)) (M : Matrix (Fin m) (Fin m) E), IsUni M → (∀ b, g (v b) = ∑ a, M a b • v a) → (g ∈ MulAction.stabilizer ((Fin N → E) ≃ₗ[E] (Fin N → E)) (Submodule.span L.O (Set.range v)) ↔ IsIntM L M) := by sorry
