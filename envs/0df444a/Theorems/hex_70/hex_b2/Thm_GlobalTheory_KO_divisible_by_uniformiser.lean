-- Prove2me | Theorems.hex_70.hex_b2.Thm_GlobalTheory_KO_divisible_by_uniformiser
-- name    : GlobalTheory.KO_divisible_by_uniformiser
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:55:26.116567+00:00
-- url     : https://prove2.me/theorems/70b25bcf-054e-4335-aa58-2bf29c262c19
-- title:
--   Global Theory: KO divisible by uniformiser
-- statement:
--   The Global Theory construction uses the KO divisible by uniformiser property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FractionRingQuotDivisibleByUniformizer.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FractionRingQuotDivisibleByUniformizer.lean#L10-L17

import Mathlib
import Definitions.hex_a9.hex_69.Def_Formalism_CharacterColumnKernels_StatementRho
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_54.hex_2b.Def_ReciprocityTheory_Hypotheses_GalCohDefs
import Definitions.hex_b0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevRepZApply
import Definitions.hex_d0.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FractionRingQuotDivisibleByUniformizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal
open GlobalTheory

theorem GlobalTheory.KO_divisible_by_uniformiser : ∀ {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}, Irreducible ϖ →
    ∀ x : Formalism.NG.KO O, ∃ y : Formalism.NG.KO O, ϖ • y = x := by sorry
