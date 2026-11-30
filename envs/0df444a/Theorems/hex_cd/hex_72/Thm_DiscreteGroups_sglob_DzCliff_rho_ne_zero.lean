-- Prove2me | Theorems.hex_cd.hex_72.Thm_DiscreteGroups_sglob_DzCliff_rho_ne_zero
-- name    : DiscreteGroups.sglob.DzCliff.rho_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:06:50.073927+00:00
-- url     : https://prove2.me/theorems/cd724f54-974d-46b0-94cc-963910c30f9b
-- title:
--   Dz Cliff: rho ne zero
-- statement:
--   The Dz Cliff construction uses the rho ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzCliff.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzCliff.lean#L25-L28

import Mathlib
import Definitions.hex_44.hex_7d.Def_Development_DiscreteGroups_GlobalIrreducibility_DzCliff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module Polynomial
set_option linter.all false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzCliff
variable {W V : Type*} [Group W] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem DiscreteGroups.sglob.DzCliff.rho_ne_zero (ρ : Representation ℂ W V) (a : W) {v : V} (hv : v ≠ 0) : ρ a v ≠ 0 := by sorry
