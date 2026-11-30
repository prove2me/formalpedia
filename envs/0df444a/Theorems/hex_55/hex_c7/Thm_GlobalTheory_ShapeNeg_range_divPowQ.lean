-- Prove2me | Theorems.hex_55.hex_c7.Thm_GlobalTheory_ShapeNeg_range_divPowQ
-- name    : GlobalTheory.ShapeNeg.range_divPowQ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:02:49.410884+00:00
-- url     : https://prove2.me/theorems/55c749c5-eda2-55c7-aefb-3e1f50b329bf
-- title:
--   Shape Neg: range div Pow Q
-- statement:
--   The Shape Neg construction uses the range div Pow Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteCardTorsionLevelFractionRingQuot.lean#L48-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteCardTorsionLevelFractionRingQuot.lean#L48-L65

import Mathlib
import Definitions.hex_a9.hex_69.Def_Formalism_CharacterColumnKernels_StatementRho
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_54.hex_2b.Def_ReciprocityTheory_Hypotheses_GalCohDefs
import Definitions.hex_b0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevRepZApply
import Definitions.hex_a5.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteCardTorsionLevelFractionRingQuot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal
noncomputable section
open GlobalTheory GlobalTheory.ShapeNeg
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem GlobalTheory.ShapeNeg.range_divPowQ {ϖ : O} (hϖ : ϖ ≠ 0) (n : ℕ) :
    LinearMap.range (divPowQ ϖ n) = LinearMap.ker ((ϖ ^ n) • LinearMap.id : Formalism.NG.KO O →ₗ[O] Formalism.NG.KO O) := by sorry
