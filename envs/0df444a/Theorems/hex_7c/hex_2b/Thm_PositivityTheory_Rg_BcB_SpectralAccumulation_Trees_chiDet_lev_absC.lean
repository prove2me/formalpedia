-- Prove2me | Theorems.hex_7c.hex_2b.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Trees_chiDet_lev_absC
-- name    : PositivityTheory.Rg.BcB.SpectralAccumulation.Trees.chiDet_lev_absC
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:59:18.525323+00:00
-- url     : https://prove2.me/theorems/7c2bedb2-de18-5f68-8db7-a162f809eb6e
-- title:
--   Trees: chi Det lev abs C
-- statement:
--   The Trees construction uses the chi Det lev abs C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/TensorOperatorTrees/TwShift.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/TensorOperatorTrees/TwShift.lean#L24-L27

import Definitions.hex_27.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_AllLeaves
import Definitions.hex_71.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PProjA
import Definitions.hex_bd.hex_cd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TensorOperatorTrees_TwShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.ParabolicProjection
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Trees
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem PositivityTheory.Rg.BcB.SpectralAccumulation.Trees.chiDet_lev_absC {r s : ℕ} (z : ℂ) (m : GA E r × GA E s) :
    chiDet (r + s) (Model.absC E z) (lev (Ad E) r s m) =
      chiDet r (Model.absC E z) m.1 * chiDet s (Model.absC E z) m.2 := by sorry
