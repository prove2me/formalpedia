-- Prove2me | Theorems.hex_b3.hex_4c.Thm_DiscreteGroups_sglob_DzFp_eq_zero_of_eq_inv_mul
-- name    : DiscreteGroups.sglob.DzFp.eq_zero_of_eq_inv_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:03:23.116893+00:00
-- url     : https://prove2.me/theorems/b34c06c3-1c6d-59be-a761-a5733f1fb68c
-- title:
--   Dz Fp: eq zero of eq inv mul
-- statement:
--   The Dz Fp construction uses the eq zero of eq inv mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFpSupp.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFpSupp.lean#L12-L17

import Mathlib
import Definitions.hex_cf.hex_c5.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFpMat
import Definitions.hex_ea.hex_7e.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFpSupp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.LocLanglands DiscreteGroups.sglob.DzRed
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFp
variable {k : Type} [Field k]

theorem DiscreteGroups.sglob.DzFp.eq_zero_of_eq_inv_mul {ψ : AddChar k Circle} {s : k} (hs : ψ s ≠ 1) {z : ℂ}
    (h : z = (((ψ s)⁻¹ : Circle) : ℂ) * z) : z = 0 := by sorry
