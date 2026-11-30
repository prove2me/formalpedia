-- Prove2me | Theorems.hex_89.hex_1a.Thm_GroundTheory_Global_HeckeCharacter_finiteComponent_conductorPart
-- name    : GroundTheory.Global.HeckeCharacter.finiteComponent_conductorPart
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:45:22.905314+00:00
-- url     : https://prove2.me/theorems/891ab037-d20e-5a76-9972-150f3e2864b4
-- title:
--   Hecke Character: finite Component conductor Part
-- statement:
--   The Hecke Character construction uses the finite Component conductor Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/EulerFactorsFinite.lean#L180-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/EulerFactorsFinite.lean#L180-L191

import Mathlib
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_68.hex_65.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFinite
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
open Classical

theorem GroundTheory.Global.HeckeCharacter.finiteComponent_conductorPart (b : (FiniteAdeleRing (𝓞 K) K)ˣ)
    (v : HeightOneSpectrum (𝓞 K)) :
    finiteComponent v (χ.conductorPart b) =
      if v.asIdeal ∣ χ.conductor then finiteComponent v b else 1 := by sorry
