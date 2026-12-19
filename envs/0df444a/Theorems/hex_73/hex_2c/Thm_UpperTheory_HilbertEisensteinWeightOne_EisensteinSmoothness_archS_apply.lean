-- Prove2me | Theorems.hex_73.hex_2c.Thm_UpperTheory_HilbertEisensteinWeightOne_EisensteinSmoothness_archS_apply
-- name    : UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness.archS_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T14:05:47.843729+00:00
-- url     : https://prove2.me/theorems/732cfb9e-4d6f-58b2-a25e-af21b3f18306
-- title:
--   Eisenstein Smoothness: arch S apply
-- statement:
--   The Eisenstein Smoothness construction uses the arch S apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/PolyVHasTemperateGrowth.lean#L75-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/PolyVHasTemperateGrowth.lean#L75-L78

import Mathlib
import Definitions.hex_0c.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_SSmooth
import Definitions.hex_de.hex_84.Def_GroundTheory_GlobalFields_TateThesis_GaussianSchwartz
import Definitions.hex_0d.hex_8f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_PolyVHasTemperateGrowth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open scoped SchwartzMap ContDiff
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness
variable (F : Type) [Field F] [NumberField F] [IsTotallyReal F]

theorem UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness.archS_apply (y : Fin 2 → UpperTheory.V.TR.Rinf F) : archS F y = arch (y 0) (y 1) := by sorry
