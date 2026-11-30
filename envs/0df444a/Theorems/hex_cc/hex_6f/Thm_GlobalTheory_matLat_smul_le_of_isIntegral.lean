-- Prove2me | Theorems.hex_cc.hex_6f.Thm_GlobalTheory_matLat_smul_le_of_isIntegral
-- name    : GlobalTheory.matLat_smul_le_of_isIntegral
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:37:10.477364+00:00
-- url     : https://prove2.me/theorems/cc6f9fb0-bbe9-5760-ac35-2693713f328d
-- title:
--   Global Theory: mat Lat smul le of is Integral
-- statement:
--   The Global Theory construction uses the mat Lat smul le of is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatLatSmulLeOfIsIntegral.lean#L14-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatLatSmulLeOfIsIntegral.lean#L14-L22

import Mathlib
import Definitions.hex_41.hex_e5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_FunctionalLowerBoundOfConditionsNumeric
import Definitions.hex_16.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatLatSmulLeOfIsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.L2.Indef Formalism.L2.Indef.Tree
open GlobalTheory

theorem GlobalTheory.matLat_smul_le_of_isIntegral {K : Type} [Field K] [NumberField K] {a b : ℕ} (c : K) (hc : IsIntegral ℤ c)
    (A : Matrix (Fin a) (Fin b) K) (M : Submodule (𝓞 K) (Fin b → K)) :
    Formalism.DivisionValues.matLat (c • A) M ≤ Formalism.DivisionValues.matLat A M := by sorry
