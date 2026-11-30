-- Prove2me | Theorems.hex_a5.hex_14.Thm_PositivityTheory_KB_SplitAffineSpectral_EigenLocalizationShapes_gpoly_eval_one
-- name    : PositivityTheory.KB.SplitAffineSpectral.EigenLocalizationShapes.gpoly_eval_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:59:46.005007+00:00
-- url     : https://prove2.me/theorems/a514e3f4-ffdc-55a3-8176-f262c08d104a
-- title:
--   Eigen Localization Shapes: gpoly eval one
-- statement:
--   The Eigen Localization Shapes construction uses the gpoly eval one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/EigenKill.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/EigenKill.lean#L12-L15

import Mathlib
import Definitions.hex_7a.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_Transfer
import Definitions.hex_6d.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_EigenKill
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SplitAffineSpectral PositivityTheory.KB.SplitAffineSpectral.EigenLocalizationShapes

theorem PositivityTheory.KB.SplitAffineSpectral.EigenLocalizationShapes.gpoly_eval_one (Λ : ℂ) : (gpoly Λ).eval 1 = Complex.normSq (1 - Λ) := by sorry
