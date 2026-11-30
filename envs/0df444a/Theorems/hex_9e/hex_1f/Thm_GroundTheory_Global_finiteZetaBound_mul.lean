-- Prove2me | Theorems.hex_9e.hex_1f.Thm_GroundTheory_Global_finiteZetaBound_mul
-- name    : GroundTheory.Global.finiteZetaBound_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:53:06.314828+00:00
-- url     : https://prove2.me/theorems/9e1f8265-0420-5be1-99a5-ce73d9542034
-- title:
--   Global: finite Zeta Bound mul
-- statement:
--   The Global construction uses the finite Zeta Bound mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/GlobalZetaFinite.lean#L262-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/GlobalZetaFinite.lean#L262-L265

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

theorem GroundTheory.Global.finiteZetaBound_mul (L : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (σ : ℝ)
    (b : (FiniteAdeleRing (𝓞 K) K)ˣ) {w : (FiniteAdeleRing (𝓞 K) K)ˣ}
    (hw : w ∈ finiteIntegralUnits K) : finiteZetaBound L σ (b * w) = finiteZetaBound L σ b := by sorry
