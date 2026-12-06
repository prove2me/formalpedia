-- Prove2me | Theorems.hex_49.hex_4a.Thm_GlobalTheory_T_hermitianDoubleCoset_secondType_family_ampSq_le
-- name    : GlobalTheory.T.hermitianDoubleCoset_secondType_family_ampSq_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:37:53.356396+00:00
-- url     : https://prove2.me/theorems/494a0518-89aa-523b-81e4-bf1aecc28cd3
-- title:
--   T: hermitian Double Coset second Type family amp Sq le
-- statement:
--   The T construction uses the hermitian Double Coset second Type family amp Sq le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HermitianDoubleCosetSecondTypeFamilyAmpSqLeStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HermitianDoubleCosetSecondTypeFamilyAmpSqLeStatement.lean#L9-L10

import Mathlib
import Definitions.hex_13.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDoubleCosetSecondTypeFamilyAmpSqLe
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_c1.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDoubleCosetSecondTypeFamilyAmpSqLeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S.Loc GlobalTheory.HL MeasureTheory
open scoped Pointwise ENNReal Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hermitianDoubleCoset_secondType_family_ampSq_le : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] (L : LocE F E), ∀ (r k : ℕ) (S : Frames L r k), 4 * r + 7 ≤ k → ∀ β J βJ : ℕ, S.ampSq (S.InFF β J βJ) ≤ ENNReal.ofReal (98 * S.Hp ^ (9 * (r + 1) ^ 2 + 12 * (r + 1)) * (4 * S.Hp ^ (4 * (r + 1))) * ((S.q : ℝ) ^ (1 - ((k : ℤ) - 2 * r - 3))) ^ 2) * S.nn := by sorry
