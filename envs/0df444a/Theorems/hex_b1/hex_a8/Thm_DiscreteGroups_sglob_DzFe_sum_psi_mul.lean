-- Prove2me | Theorems.hex_b1.hex_a8.Thm_DiscreteGroups_sglob_DzFe_sum_psi_mul
-- name    : DiscreteGroups.sglob.DzFe.sum_psi_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:50:02.686371+00:00
-- url     : https://prove2.me/theorems/b1a8ee1f-4311-509b-a106-a7315b153799
-- title:
--   Dz Fe: sum psi mul
-- statement:
--   The Dz Fe construction uses the sum psi mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeOrth.lean#L16-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeOrth.lean#L16-L31

import Mathlib
import Definitions.hex_07.hex_b3.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeOrth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFe
variable {g : ℕ} [Fact g.Prime]

theorem DiscreteGroups.sglob.DzFe.sum_psi_mul (ψ₀ : AddChar (ZMod g) Circle) (hψ : ψ₀ ≠ 1) (c : ZMod g) :
    ∑ t : ZMod g, (ψ₀ (t * c) : ℂ) = if c = 0 then (g : ℂ) else 0 := by sorry
