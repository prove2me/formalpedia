-- Prove2me | Theorems.hex_92.hex_40.Thm_DiscreteGroups_sglob_DzFe_rhs_sum
-- name    : DiscreteGroups.sglob.DzFe.rhs_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:26:01.43685+00:00
-- url     : https://prove2.me/theorems/9240d9c5-1e89-5b0e-8c3d-36cb9fd4a68c
-- title:
--   Dz Fe: rhs sum
-- statement:
--   The Dz Fe construction uses the rhs sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/RhoInvMulSelf.lean#L113-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/RhoInvMulSelf.lean#L113-L151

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

theorem DiscreteGroups.sglob.DzFe.rhs_sum {j : ℕ} (hj : j < m) (l : Module.Dual ℂ τ) (hl : IsFunctional ψ₀ τ.ρ l) (v : τ)
    (hB : ∀ h, IsRowFix j h → τ.ρ h v = v) :
    ∑ y : Gn g (m + 1), (if IsY j (y : Mt g (m + 1)) then
        (ψ₀ (trace (y : Mt g (m + 1)) - (y : Mt g (m + 1)) 0 0) : ℂ) * l (τ.ρ y⁻¹ v) else 0) =
      (Fintype.card ((SIdx m → ZMod g) × (ZMod g)ˣ × (WIdx m j → ZMod g)) : ℂ) *
        l (τ.ρ (cyc g (m + 1))⁻¹ v) := by sorry
