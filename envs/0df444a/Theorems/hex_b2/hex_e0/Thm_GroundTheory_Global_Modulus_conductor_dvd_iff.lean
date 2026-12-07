-- Prove2me | Theorems.hex_b2.hex_e0.Thm_GroundTheory_Global_Modulus_conductor_dvd_iff
-- name    : GroundTheory.Global.Modulus.conductor_dvd_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:49:53.373854+00:00
-- url     : https://prove2.me/theorems/b2e00137-2bb1-569b-9eb0-7a59a505ed18
-- title:
--   Modulus: conductor dvd iff
-- statement:
--   The Modulus construction uses the conductor dvd iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/Conductor.lean#L66-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/Conductor.lean#L66-L75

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

theorem GroundTheory.Global.Modulus.conductor_dvd_iff (𝔪 : Modulus K) :
    conductor K L ∣ 𝔪 ↔ (∀ v, localConductorExponent L v ≤ 𝔪.exponent v) ∧
      ∀ w : {w : InfinitePlace K // w.IsReal}, w ∉ 𝔪.real → infiniteLocalSymbol L w.1 = 1 := by sorry
