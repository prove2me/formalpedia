-- Prove2me | Theorems.hex_c0.hex_1b.Thm_GroundTheory_Global_absNorm_asIdeal_pos
-- name    : GroundTheory.Global.absNorm_asIdeal_pos
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:04:47.077134+00:00
-- url     : https://prove2.me/theorems/c01bea00-d94c-59c7-aab5-4f070c63b9be
-- title:
--   Global: abs Norm as Ideal pos
-- statement:
--   The Global construction uses the abs Norm as Ideal pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/GlobalZetaFinite.lean#L69-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/GlobalZetaFinite.lean#L69-L70

import Mathlib
import Definitions.hex_5c.hex_f4.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasureCosets
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory
open scoped NumberField.AdeleRing ENNReal NNReal nonZeroDivisors
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup WithZero

theorem GroundTheory.Global.absNorm_asIdeal_pos (v : HeightOneSpectrum (𝓞 K)) : (0 : ℝ) < Ideal.absNorm v.asIdeal := by sorry
