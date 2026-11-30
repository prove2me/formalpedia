-- Prove2me | Theorems.hex_9c.hex_62.Thm_DiscreteGroups_sglob_DzFe_psiC_apply
-- name    : DiscreteGroups.sglob.DzFe.psiC_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:27:12.629936+00:00
-- url     : https://prove2.me/theorems/9c62df02-c625-4dff-914d-badfd738d253
-- title:
--   Dz Fe: psi C apply
-- statement:
--   The Dz Fe construction uses the psi C apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeOrth.lean#L14-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeOrth.lean#L14-L14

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

theorem DiscreteGroups.sglob.DzFe.psiC_apply (ψ₀ : AddChar (ZMod g) Circle) (x : ZMod g) : psiC ψ₀ x = (ψ₀ x : ℂ) := by sorry
