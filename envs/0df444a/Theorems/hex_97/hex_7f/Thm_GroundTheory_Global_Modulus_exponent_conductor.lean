-- Prove2me | Theorems.hex_97.hex_7f.Thm_GroundTheory_Global_Modulus_exponent_conductor
-- name    : GroundTheory.Global.Modulus.exponent_conductor
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:50:06.947624+00:00
-- url     : https://prove2.me/theorems/977fc6b6-4227-5ff3-a34d-52992be8bdcc
-- title:
--   Modulus: exponent conductor
-- statement:
--   The Modulus construction uses the exponent conductor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/Conductor.lean#L62-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/Conductor.lean#L62-L64

import Mathlib
import Definitions.hex_51.hex_6c.Def_GroundTheory_GlobalFields_ClassFieldConsequences_ConductorLocal
import Definitions.hex_63.hex_53.Def_GroundTheory_GlobalFields_ClassFieldConsequences_Conductor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup SemiLocal WithZero Function
open scoped NumberField.LiesOver
noncomputable section
universe u
variable {K : Type*} [Field K] [NumberField K]
variable (K) (L : Type*) [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
  [IsMulCommutative (L ≃ₐ[K] L)]
variable {K}
open GroundTheory.Global.Modulus

theorem GroundTheory.Global.Modulus.exponent_conductor (v : HeightOneSpectrum (𝓞 K)) :
    (conductor K L).exponent v = localConductorExponent L v := by sorry
