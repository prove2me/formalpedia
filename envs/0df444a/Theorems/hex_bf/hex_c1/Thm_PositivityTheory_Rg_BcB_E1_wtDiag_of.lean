-- Prove2me | Theorems.hex_bf.hex_c1.Thm_PositivityTheory_Rg_BcB_E1_wtDiag_of
-- name    : PositivityTheory.Rg.BcB.E1.wtDiag_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T08:04:55.51409+00:00
-- url     : https://prove2.me/theorems/bfc1eeb2-2b49-5584-bb9d-c37df369bb22
-- title:
--   E1: wt Diag of
-- statement:
--   The E1 construction uses the wt Diag of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ThetaCellCovers/CutCountOf.lean#L41-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ThetaCellCovers/CutCountOf.lean#L41-L49

import Definitions.hex_de.hex_c2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_SFunOf
import Definitions.hex_c9.hex_e0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_AdmissibleLeHolds
import Definitions.hex_ca.hex_24.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_CutCountOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.Rg.Rs
open scoped ENNReal Pointwise
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E1
attribute [local instance] borelH

theorem PositivityTheory.Rg.BcB.E1.wtDiag_of (h : RatProper) (h1 : CntBasic) (h2 : WtCount) : WtDiag := by sorry
