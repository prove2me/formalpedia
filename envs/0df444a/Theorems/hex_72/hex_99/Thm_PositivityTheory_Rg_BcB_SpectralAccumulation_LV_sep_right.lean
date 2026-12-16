-- Prove2me | Theorems.hex_72.hex_99.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_LV_sep_right
-- name    : PositivityTheory.Rg.BcB.SpectralAccumulation.LV.sep_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T23:02:37.17793+00:00
-- url     : https://prove2.me/theorems/7299645a-ee18-58ab-afaa-01419101d364
-- title:
--   LV: sep right
-- statement:
--   The LV construction uses the sep right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LimitPairSpaces/TypeBOfMemTypSp.lean#L90-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LimitPairSpaces/TypeBOfMemTypSp.lean#L90-L101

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

theorem PositivityTheory.Rg.BcB.SpectralAccumulation.LV.sep_right {X Y V : Type} [AddCommGroup V] [Module ℂ V] (j : V →ₗ[ℂ] (Y → ℂ)) (hj : Function.Injective j)
    (B : Submodule ℂ V) {n : ℕ} (g : Fin n → X → ℂ) (f : Fin n → V)
    (hs : ∀ x, ∃ χ ∈ B, j χ = fun y => ∑ i, g i x * j (f i) y) :
    ∃ f' : Fin n → V, (∀ i, f' i ∈ B) ∧ ∀ x y, ∑ i, g i x * j (f i) y = ∑ i, g i x * j (f' i) y := by sorry
