-- Prove2me | Theorems.hex_8c.hex_64.Thm_GroundTheory_ProfCoh_sub_one_pow_prime_pow
-- name    : GroundTheory.ProfCoh.sub_one_pow_prime_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:01:42.52639+00:00
-- url     : https://prove2.me/theorems/8c64bd11-8bd0-568c-ad50-ad3dce4da006
-- title:
--   Prof Coh: sub one pow prime pow
-- statement:
--   The Prof Coh construction uses the sub one pow prime pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/MainCoind.lean#L237-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/MainCoind.lean#L237-L242

import Mathlib
import Definitions.hex_68.hex_eb.Def_GroundTheory_ProfiniteCohomology_EulerChar
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
import Definitions.hex_01.hex_80.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_LongExactSequence
import Definitions.hex_d8.hex_61.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_MainCoind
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
open CategoryTheory
universe u
variable {k G : Type u} [CommRing k] [Group G]
variable {A : Type*} [AddCommGroup A] [Module k A]

theorem GroundTheory.ProfCoh.sub_one_pow_prime_pow {p : ℕ} [Fact p.Prime] (h : ∀ a : A, p • a = 0) (R : Module.End k A)
    (a : ℕ) : (R - 1) ^ (p ^ a) = R ^ (p ^ a) - 1 := by sorry
