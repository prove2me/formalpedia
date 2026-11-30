-- Prove2me | Theorems.hex_8d.hex_9c.Thm_GroundTheory_Global_zetaTerm_nonneg
-- name    : GroundTheory.Global.zetaTerm_nonneg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:47:49.919453+00:00
-- url     : https://prove2.me/theorems/8d9cb8e6-7101-5926-b156-4b707ab02dfa
-- title:
--   Global: zeta Term nonneg
-- statement:
--   The Global construction uses the zeta Term nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/GlobalZetaFinite.lean#L154-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/GlobalZetaFinite.lean#L154-L158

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

theorem GroundTheory.Global.zetaTerm_nonneg (L : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (σ : ℝ)
    (n : HeightOneSpectrum (𝓞 K) →₀ ℤ) : 0 ≤ zetaTerm L σ n := by sorry
