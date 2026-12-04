-- Prove2me | Theorems.hex_8a.hex_8e.Thm_GroundTheory_Global_finiteFourier_finiteFourier
-- name    : GroundTheory.Global.finiteFourier_finiteFourier
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T10:22:53.006063+00:00
-- url     : https://prove2.me/theorems/8a8e8a70-6bc7-5be9-b190-81c982bbb481
-- title:
--   Global: finite Fourier finite Fourier
-- statement:
--   The Global construction uses the finite Fourier finite Fourier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhatFinite.lean#L337-L374
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhatFinite.lean#L337-L374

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

theorem GroundTheory.Global.finiteFourier_finiteFourier {f : 𝔸ᶠ[K] → ℂ} (hf : f ∈ finiteSchwartzBruhat K) :
    finiteFourier K (finiteFourier K f) = fun x ↦ f (-x) := by sorry
