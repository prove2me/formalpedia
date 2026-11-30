-- Prove2me | Theorems.hex_63.hex_44.Thm_GroundTheory_Global_HeckeCharacter_finiteTestFun_units_mul
-- name    : GroundTheory.Global.HeckeCharacter.finiteTestFun_units_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:45:37.817634+00:00
-- url     : https://prove2.me/theorems/6344a730-cda4-5ee1-ad8b-e1dcf7830a70
-- title:
--   Hecke Character: finite Test Fun units mul
-- statement:
--   The Hecke Character construction uses the finite Test Fun units mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/EulerFactorsFourierFinite.lean#L177-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/EulerFactorsFourierFinite.lean#L177-L199

import Mathlib
import Definitions.hex_d8.hex_ae.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsInverse
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_14.hex_31.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFourierFinite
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

theorem GroundTheory.Global.HeckeCharacter.finiteTestFun_units_mul (u : (FiniteAdeleRing (𝓞 K) K)ˣ)
    (hu : ∀ v, Valued.v ((u : FiniteAdeleRing (𝓞 K) K) v) = 1) (x : FiniteAdeleRing (𝓞 K) K) :
    χ.finiteTestFun ((u : FiniteAdeleRing (𝓞 K) K) * x) = (χ.conductorChar u)⁻¹ * χ.finiteTestFun x := by sorry
