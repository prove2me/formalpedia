-- Prove2me | Theorems.hex_8c.hex_ee.Thm_GlobalTheory_CompanionTheory_Ar_HodgeChar0_mem_of_sum_mem
-- name    : GlobalTheory.CompanionTheory.Ar.HodgeChar0.mem_of_sum_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:13:01.767808+00:00
-- url     : https://prove2.me/theorems/8ceea3d9-17c0-5394-b62c-4f79dfbf5d5a
-- title:
--   Hodge Char0: mem of sum mem
-- statement:
--   The Hodge Char0 construction uses the mem of sum mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeCptAwayFromPrimes.lean#L113-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeCptAwayFromPrimes.lean#L113-L145

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_8d.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGenericStatement
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_04.hex_dc.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RegularUnitPoints
import Definitions.hex_5e.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptAwayFromPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeChar0
variable {Ω E : Type} [Field Ω] [AddCommGroup E] [Module Ω E] {R : Subring Ω}

theorem GlobalTheory.CompanionTheory.Ar.HodgeChar0.mem_of_sum_mem (P : Submodule R E) {O : Type} [CommRing O] (ρ : O →+* Module.End Ω E) {I : Type}
    [DecidableEq I] (σ : I → (O →+* Ω)) (hst : ∀ a, ∀ e ∈ P, ρ a e ∈ P) (hreg : ∀ s a, σ s a ∈ R)
    (hsep : ∀ s t, s ≠ t → ∃ a, σ s a ≠ σ t a ∧ (σ s a - σ t a)⁻¹ ∈ R) (A : Finset I) :
    ∀ f : I → E, (∀ s ∈ A, f s ∈ eigSp ρ (σ s)) → (∑ s ∈ A, f s) ∈ P → ∀ s ∈ A, f s ∈ P := by sorry
