-- Prove2me | Theorems.hex_52.hex_21.Thm_GlobalTheory_CompanionTheory_TempRes_isPurePair_iff
-- name    : GlobalTheory.CompanionTheory.TempRes.isPurePair_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:38:36.286647+00:00
-- url     : https://prove2.me/theorems/5221eb57-fbf8-5ede-8f5e-1f699cd64ed6
-- title:
--   Temp Res: is Pure Pair iff
-- statement:
--   The Temp Res construction uses the is Pure Pair iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TemperedRestriction.lean#L94-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TemperedRestriction.lean#L94-L107

import Mathlib
import Definitions.hex_d9.hex_51.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_TemperednessTransfer
import Definitions.hex_39.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedRestriction
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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

theorem GlobalTheory.CompanionTheory.TempRes.isPurePair_iff (a : WDRep h V) {φ ψ : Weil h} {f : ℕ} (hf : f ≠ 0) (hφ : deg φ = 1) (hψ : deg ψ = f) :
    IsPurePair (((normV w : ℕ) : ℝ) ^ f) (a.ρ ψ) a.N ↔ IsPurePair ((normV w : ℕ) : ℝ) (a.ρ φ) a.N := by sorry
