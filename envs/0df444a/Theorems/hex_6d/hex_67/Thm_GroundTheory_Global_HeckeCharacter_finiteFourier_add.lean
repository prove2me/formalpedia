-- Prove2me | Theorems.hex_6d.hex_67.Thm_GroundTheory_Global_HeckeCharacter_finiteFourier_add
-- name    : GroundTheory.Global.HeckeCharacter.finiteFourier_add
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:05:20.334573+00:00
-- url     : https://prove2.me/theorems/6d67264f-7618-5cd9-9750-7658fac94000
-- title:
--   Hecke Character: finite Fourier add
-- statement:
--   The Hecke Character construction uses the finite Fourier add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/EulerFactorsFourierFinite.lean#L108-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/EulerFactorsFourierFinite.lean#L108-L122

import Mathlib
import Definitions.hex_d8.hex_ae.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsInverse
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_14.hex_31.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFourierFinite
import Theorems.hex_f8.hex_38.Thm_GroundTheory_Global_finiteFourier_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Topology Filter
  MeasureTheory WithZero
open scoped NumberField.AdeleRing nonZeroDivisors
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)

theorem GroundTheory.Global.HeckeCharacter.finiteFourier_add {y h : FiniteAdeleRing (𝓞 K) K}
    (hh : ∀ v, Valued.v (h v) ≤ exp (differentExp v)) :
    finiteFourier K χ.finiteTestFun (y + h) = finiteFourier K χ.finiteTestFun y := by sorry
