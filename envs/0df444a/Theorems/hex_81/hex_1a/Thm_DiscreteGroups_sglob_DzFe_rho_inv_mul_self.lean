-- Prove2me | Theorems.hex_81.hex_1a.Thm_DiscreteGroups_sglob_DzFe_rho_inv_mul_self
-- name    : DiscreteGroups.sglob.DzFe.rho_inv_mul_self
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:29:10.940347+00:00
-- url     : https://prove2.me/theorems/811a1751-45f9-50f6-a5ef-40dabe3d8661
-- title:
--   Dz Fe: rho inv mul self
-- statement:
--   The Dz Fe construction uses the rho inv mul self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/RhoInvMulSelf.lean#L110-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/RhoInvMulSelf.lean#L110-L111

import Mathlib
import Definitions.hex_08.hex_e6.Def_Development_DiscreteGroups_GlobalIrreducibility_IsRowFixConj
import Definitions.hex_3d.hex_a6.Def_Development_DiscreteGroups_GlobalIrreducibility_RhoInvMulSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open GlobalTheory.GLq GlobalTheory.Whittaker GlobalTheory.SmGL Matrix
open scoped Classical
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFe
variable {g : ℕ} [Fact g.Prime] {m : ℕ}
variable (ψ₀ : AddChar (ZMod g) Circle) (τ : FDRep ℂ (Gn g (m + 1)))

theorem DiscreteGroups.sglob.DzFe.rho_inv_mul_self (a : Gn g (m + 1)) (x : τ) : τ.ρ a⁻¹ (τ.ρ a x) = x := by sorry
