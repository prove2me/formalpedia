-- Prove2me | Theorems.hex_5b.hex_f4.Thm_GlobalTheory_CompanionTheory_TempRes_tempered_resRep
-- name    : GlobalTheory.CompanionTheory.TempRes.tempered_resRep
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:38:39.74899+00:00
-- url     : https://prove2.me/theorems/5bf4c60b-ace3-5a27-8281-e862e971fac6
-- title:
--   Temp Res: tempered res Rep
-- statement:
--   The Temp Res construction uses the tempered res Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TemperedRestriction.lean#L125-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TemperedRestriction.lean#L125-L138

import Mathlib
import Definitions.hex_d9.hex_51.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_TemperednessTransfer
import Definitions.hex_39.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedRestriction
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
variable {E E' Ω : Type} [Field E] [NumberField E] [Field E'] [NumberField E'] [Field Ω]
  [Algebra E E'] [Algebra E Ω] [Algebra E' Ω] [IsScalarTower E E' Ω] [IsAlgClosure E Ω] [IsAlgClosure E' Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {w' : HeightOneSpectrum (𝓞 E')}
  (h : IsPlaceOver A w) (h' : IsPlaceOver A w')
  {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem GlobalTheory.CompanionTheory.TempRes.tempered_resRep (a : WDRep h V) : (resRep h h' a).Tempered ↔ a.Tempered := by sorry
