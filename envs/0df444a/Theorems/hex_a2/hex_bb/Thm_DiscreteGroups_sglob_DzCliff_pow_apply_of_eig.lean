-- Prove2me | Theorems.hex_a2.hex_bb.Thm_DiscreteGroups_sglob_DzCliff_pow_apply_of_eig
-- name    : DiscreteGroups.sglob.DzCliff.pow_apply_of_eig
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:07:07.220936+00:00
-- url     : https://prove2.me/theorems/a2bb9363-2bea-49cf-815d-77a29bcd20b2
-- title:
--   Dz Cliff: pow apply of eig
-- statement:
--   The Dz Cliff construction uses the pow apply of eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzCliff.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzCliff.lean#L14-L17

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

theorem DiscreteGroups.sglob.DzCliff.pow_apply_of_eig {f : End ℂ V} {v : V} {c : ℂ} (hv : f v = c • v) (m : ℕ) : (f ^ m) v = c ^ m • v := by sorry
