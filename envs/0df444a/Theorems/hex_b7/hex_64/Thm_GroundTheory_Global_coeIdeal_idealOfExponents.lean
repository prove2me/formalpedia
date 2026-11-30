-- Prove2me | Theorems.hex_b7.hex_64.Thm_GroundTheory_Global_coeIdeal_idealOfExponents
-- name    : GroundTheory.Global.coeIdeal_idealOfExponents
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:20:16.878058+00:00
-- url     : https://prove2.me/theorems/b764b458-1614-46bc-9481-b3def3b4ab82
-- title:
--   Global: coe Ideal ideal Of Exponents
-- statement:
--   The Global construction uses the coe Ideal ideal Of Exponents property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/GlobalZetaFinite.lean#L167-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/GlobalZetaFinite.lean#L167-L172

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

theorem GroundTheory.Global.coeIdeal_idealOfExponents {k : HeightOneSpectrum (𝓞 K) →₀ ℤ} (hk : ∀ v, 0 ≤ k v) :
    ((idealOfExponents k : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) =
      k.prod fun v n ↦ (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ n := by sorry
