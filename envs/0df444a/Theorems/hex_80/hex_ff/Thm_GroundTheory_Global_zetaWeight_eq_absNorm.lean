-- Prove2me | Theorems.hex_80.hex_ff.Thm_GroundTheory_Global_zetaWeight_eq_absNorm
-- name    : GroundTheory.Global.zetaWeight_eq_absNorm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:53:52.303566+00:00
-- url     : https://prove2.me/theorems/80ff9001-1c2e-5a97-bf35-31011e06874e
-- title:
--   Global: zeta Weight eq abs Norm
-- statement:
--   The Global construction uses the zeta Weight eq abs Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/GlobalZetaFinite.lean#L184-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/GlobalZetaFinite.lean#L184-L193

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

theorem GroundTheory.Global.zetaWeight_eq_absNorm {σ : ℝ} {k : HeightOneSpectrum (𝓞 K) →₀ ℤ} (hk : ∀ v, 0 ≤ k v) :
    zetaWeight σ k = ((Ideal.absNorm (idealOfExponents k) : ℝ) ^ σ)⁻¹ := by sorry
