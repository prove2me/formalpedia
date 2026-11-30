-- Prove2me | Theorems.hex_a1.hex_e6.Thm_GroundTheory_Global_finiteFourier_smul
-- name    : GroundTheory.Global.finiteFourier_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:52:30.72705+00:00
-- url     : https://prove2.me/theorems/a1e6252d-1082-57ba-aa09-bb1c11584ecd
-- title:
--   Global: finite Fourier smul
-- statement:
--   The Global construction uses the finite Fourier smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhatFinite.lean#L208-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/SchwartzBruhatFinite.lean#L208-L212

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

theorem GroundTheory.Global.finiteFourier_smul (c : ℂ) (f : 𝔸ᶠ[K] → ℂ) :
    finiteFourier K (c • f) = c • finiteFourier K f := by sorry
