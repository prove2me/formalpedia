-- Prove2me | Theorems.hex_9e.hex_0b.Thm_GlobalTheory_CompanionTheory_TempRes_exists_pow_eq
-- name    : GlobalTheory.CompanionTheory.TempRes.exists_pow_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:38:20.853639+00:00
-- url     : https://prove2.me/theorems/9e0bba61-af9f-57c9-b242-53c4bff20092
-- title:
--   Temp Res: exists pow eq
-- statement:
--   The Temp Res construction uses the exists pow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TemperedRestriction.lean#L66-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TemperedRestriction.lean#L66-L92

import Mathlib
import Definitions.hex_d9.hex_51.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_TemperednessTransfer
import Definitions.hex_39.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedRestriction
import Theorems.hex_98.hex_0c.Thm_GlobalTheory_TameInertiaGen_exists_pow_eq
import Theorems.hex_da.hex_ad.Thm_Reformulated_AutPerF_IsUnitBall_exists_pow_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne Module
open PositivityTheory.Pf1.CLGD.DescRes LocalGlobalAboveLAlt
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TempRes
variable {E Ω : Type*} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
  {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem GlobalTheory.CompanionTheory.TempRes.exists_pow_eq (a : WDRep h V) {φ ψ : Weil h} {d : ℕ} (hφ : deg φ = 1) (hψ : deg ψ = d) :
    ∃ M : ℕ, 0 < M ∧ a.ρ ψ ^ M = a.ρ φ ^ (d * M) := by sorry
