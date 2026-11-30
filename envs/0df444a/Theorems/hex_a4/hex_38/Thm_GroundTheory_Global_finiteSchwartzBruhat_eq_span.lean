-- Prove2me | Theorems.hex_a4.hex_38.Thm_GroundTheory_Global_finiteSchwartzBruhat_eq_span
-- name    : GroundTheory.Global.finiteSchwartzBruhat_eq_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:52:31.178408+00:00
-- url     : https://prove2.me/theorems/a4383e3b-57e2-5e05-9403-24cb9b017849
-- title:
--   Global: finite Schwartz Bruhat eq span
-- statement:
--   The Global construction uses the finite Schwartz Bruhat eq span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhatFinite.lean#L171-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhatFinite.lean#L171-L180

import Mathlib
import Definitions.hex_85.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatDual
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory Measure WithZero
  Topology Filter
open scoped NumberField.AdeleRing ENNReal NNReal Pointwise nonZeroDivisors
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.Global.finiteSchwartzBruhat_eq_span :
    finiteSchwartzBruhat K = Submodule.span ℂ
      (Set.range fun p : (FractionalIdeal (𝓞 K)⁰ K)ˣ × 𝔸ᶠ[K] ↦ cosetIndicator p.1 p.2) := by sorry
