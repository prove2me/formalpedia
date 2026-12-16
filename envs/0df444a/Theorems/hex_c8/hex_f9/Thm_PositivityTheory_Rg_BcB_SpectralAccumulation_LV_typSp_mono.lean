-- Prove2me | Theorems.hex_c8.hex_f9.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_LV_typSp_mono
-- name    : PositivityTheory.Rg.BcB.SpectralAccumulation.LV.typSp_mono
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:58:59.919968+00:00
-- url     : https://prove2.me/theorems/c8f90aa9-2136-5d26-a7f5-6ee651195b6b
-- title:
--   LV: typ Sp mono
-- statement:
--   The LV construction uses the typ Sp mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LimitPairSpaces/TypeBOfMemTypSp.lean#L45-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LimitPairSpaces/TypeBOfMemTypSp.lean#L45-L47

import Definitions.hex_42.hex_38.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LimitPairSpaces_TensorSpanEqPairSpace
import Definitions.hex_a0.hex_02.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LimitPairSpaces_TypeBOfMemTypSp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.LV
open PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.E
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem PositivityTheory.Rg.BcB.SpectralAccumulation.LV.typSp_mono {N : ℕ} {K K' : Subgroup (GL (Fin N) (Af E))} {W W' : Submodule ℂ (Kinf E N → ℂ)}
    {U U' : Submodule ℂ (Sm E N)} (hK : K' ≤ K) (hW : W ≤ W') (hU : U ≤ U') : TypSp K W U ≤ TypSp K' W' U' := by sorry
