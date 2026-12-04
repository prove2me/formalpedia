-- Prove2me | Theorems.hex_6b.hex_2a.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_TwistConcentration_chiDet_unip
-- name    : PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.TwistConcentration.chiDet_unip
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:00:29.471688+00:00
-- url     : https://prove2.me/theorems/6b2abab4-ef6a-52cb-a31d-b319731f0fba
-- title:
--   Twist Concentration: chi Det unip
-- statement:
--   The Twist Concentration construction uses the chi Det unip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LieSumDecompositions/PTwConc.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LieSumDecompositions/PTwConc.lean#L15-L17

import Definitions.hex_f6.hex_f0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_SplitInv
import Definitions.hex_71.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PProjA
import Definitions.hex_bd.hex_cd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TensorOperatorTrees_TwShift
import Definitions.hex_10.hex_5e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PTwConc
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
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CompanionTheory.CTFin GlobalTheory.SmGL PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Cz PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.TwistConcentration
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
omit [IsCMField E]

theorem PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.TwistConcentration.chiDet_unip {a r : ℕ} (χ : Formalism.L2.Host.HChar E) (x : BlockIx a r → Ad E) : chiDet a χ (unip x) = 1 := by sorry
