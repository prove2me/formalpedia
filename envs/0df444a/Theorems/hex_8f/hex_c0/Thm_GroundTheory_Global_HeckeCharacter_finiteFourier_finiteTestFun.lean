-- Prove2me | Theorems.hex_8f.hex_c0.Thm_GroundTheory_Global_HeckeCharacter_finiteFourier_finiteTestFun
-- name    : GroundTheory.Global.HeckeCharacter.finiteFourier_finiteTestFun
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:53:46.19185+00:00
-- url     : https://prove2.me/theorems/8fc070f7-6eb6-47f6-b0d8-a6265b99e148
-- title:
--   Hecke Character: finite Fourier finite Test Fun
-- statement:
--   The Hecke Character construction uses the finite Fourier finite Test Fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/EulerFactorsFourierFinite.lean#L321-L440
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/EulerFactorsFourierFinite.lean#L321-L440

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

theorem GroundTheory.Global.HeckeCharacter.finiteFourier_finiteTestFun (δ : (FiniteAdeleRing (𝓞 K) K)ˣ)
    (hδ : ∀ v, Valued.v ((δ : FiniteAdeleRing (𝓞 K) K) v) = exp (-(χ.condExp v + differentExp v)))
    (y : FiniteAdeleRing (𝓞 K) K) :
    finiteFourier K χ.finiteTestFun y =
      finiteFourier K χ.finiteTestFun ((δ⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K) *
        (χ⁻¹).finiteTestFun ((δ : FiniteAdeleRing (𝓞 K) K) * y) := by sorry
