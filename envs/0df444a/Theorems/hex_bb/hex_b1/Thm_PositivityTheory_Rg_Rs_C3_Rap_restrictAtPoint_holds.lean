-- Prove2me | Theorems.hex_bb.hex_b1.Thm_PositivityTheory_Rg_Rs_C3_Rap_restrictAtPoint_holds
-- name    : PositivityTheory.Rg.Rs.C3.Rap.restrictAtPoint_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:03:37.414864+00:00
-- url     : https://prove2.me/theorems/bbb1bc6e-fd66-5874-9f64-3029bdf3b6f5
-- title:
--   Rap: restrict At Point holds
-- statement:
--   The Rap construction uses the restrict At Point holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/IwasawaCompletion/RestrictAtPointHolds.lean#L15-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/IwasawaCompletion/RestrictAtPointHolds.lean#L15-L77

import Definitions.hex_b8.hex_2a.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_LsProps
import Definitions.hex_2e.hex_7a.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_IwasawaCompletion_ExistsIwasawaLeft
import Definitions.hex_ba.hex_af.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_IwasawaCompletion_RestrictAtPointHolds
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.C3 PositivityTheory.Rg.Rs.C3.Rap
open PositivityTheory.RSHS.LS PositivityTheory.Rg.Rs.C3.Fl

theorem PositivityTheory.Rg.Rs.C3.Rap.restrictAtPoint_holds : RestrictAtPoint := by sorry
