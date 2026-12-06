-- Prove2me | Theorems.hex_d2.hex_77.Thm_PositivityTheory_Rg_BcB_F_LemDd_InfUniq_holds
-- name    : PositivityTheory.Rg.BcB.F.LemDd.InfUniq_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:02:27.527152+00:00
-- url     : https://prove2.me/theorems/d277030b-a066-514c-b1f6-f6a5e60fec9d
-- title:
--   Lem Dd: Inf Uniq holds
-- statement:
--   The Lem Dd construction uses the Inf Uniq holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/PolynomialPairSpaces/InfUniq.lean#L41-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/PolynomialPairSpaces/InfUniq.lean#L41-L47

import Definitions.hex_ea.hex_32.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_InfParts
import Definitions.hex_22.hex_aa.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_PolynomialPairSpaces_InfUniq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.LemDd

theorem PositivityTheory.Rg.BcB.F.LemDd.InfUniq_holds : InfUniq := by sorry
