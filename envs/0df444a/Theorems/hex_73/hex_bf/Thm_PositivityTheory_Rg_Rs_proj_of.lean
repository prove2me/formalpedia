-- Prove2me | Theorems.hex_73.hex_bf.Thm_PositivityTheory_Rg_Rs_proj_of
-- name    : PositivityTheory.Rg.Rs.proj_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:57:57.240155+00:00
-- url     : https://prove2.me/theorems/73bf5073-6a98-50fa-be2e-fb7a8824de98
-- title:
--   Rs: proj of
-- statement:
--   The Rs construction uses the proj of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/ProjOf.lean#L11-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/ProjOf.lean#L11-L54

import Definitions.hex_71.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PProjA
import Definitions.hex_00.hex_e0.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_ProjOf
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
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs
open ParabolicProjection

theorem PositivityTheory.Rg.Rs.proj_of (hP : Pr) (hT : SliceTens) (hI : IndMap) : Proj := by sorry
