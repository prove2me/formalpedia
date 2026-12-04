-- Prove2me | Theorems.hex_75.hex_45.Thm_GroundTheory_ProfCoh_sum_coordTensor_tmul
-- name    : GroundTheory.ProfCoh.sum_coordTensor_tmul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:25:35.76375+00:00
-- url     : https://prove2.me/theorems/754584c1-0037-5107-8ed5-82ac90de93a4
-- title:
--   Prof Coh: sum coord Tensor tmul
-- statement:
--   The Prof Coh construction uses the sum coord Tensor tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalEulerCharacteristic/ShaTwist.lean#L27-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalEulerCharacteristic/ShaTwist.lean#L27-L37

import Mathlib
import Definitions.hex_de.hex_75.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_ShaDescent
import Definitions.hex_ee.hex_f8.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_CoprimeTwist
import Definitions.hex_65.hex_8b.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_AdditiveInvariants
import Definitions.hex_31.hex_bc.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_ShaTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory Representation
universe u
noncomputable section
variable {k H N : Type*} [CommRing k] [AddCommGroup H] [Module k H] [AddCommGroup N] [Module k N]
  {ι : Type*} [Fintype ι] (b : Module.Basis ι k N)

theorem GroundTheory.ProfCoh.sum_coordTensor_tmul (z : TensorProduct k H N) : ∑ i, coordTensor b i z ⊗ₜ[k] b i = z := by sorry
