-- Prove2me | Theorems.hex_d9.hex_59.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_KTypeSlices_typeB_lt
-- name    : PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.KTypeSlices.typeB_lt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:22:52.271223+00:00
-- url     : https://prove2.me/theorems/d959dc57-5c8a-54a9-b2d8-6771330ea96f
-- title:
--   KType Slices: type B lt
-- statement:
--   The KType Slices construction uses the type B lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LieSumDecompositions/PTypes.lean#L13-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LieSumDecompositions/PTypes.lean#L13-L19

import Definitions.hex_d9.hex_99.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PTypesW
import Definitions.hex_24.hex_2b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PTypesK
import Definitions.hex_ec.hex_c2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PTypes
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Cz PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.KTypeSlices
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.KTypeSlices.typeB_lt {n : ℕ} {K' : Subgroup (GL (Fin n) (Af E))} {W' : Submodule ℂ (Kinf E n → ℂ)} {f : Sm E n}
    (h : SpectralAccumulation.TypeB K' W' f) (g : GA E n) :
    (fun κ : Kinf E n => f.1 (g * infGL E n (Unitary.toUnits κ))) ∈ lt W' := by sorry
