-- Prove2me | Theorems.hex_d3.hex_4d.Thm_PositivityTheory_Rg_Rs_JExpNegGlue_aInf_comm
-- name    : PositivityTheory.Rg.Rs.JExpNegGlue.aInf_comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T23:16:58.357609+00:00
-- url     : https://prove2.me/theorems/d34da8d9-d2fc-586b-9855-5715d7d9cb30
-- title:
--   JExp Neg Glue: a Inf comm
-- statement:
--   The JExp Neg Glue construction uses the a Inf comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/ExponentialGluing/ExpNegGlueHolds.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/ExponentialGluing/ExpNegGlueHolds.lean#L10-L15

import Definitions.hex_a1.hex_27.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ExponentialGluing_DecTranslate
import Definitions.hex_59.hex_3b.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ExponentialGluing_ExpNegGlueHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.JExpNegGlue

theorem PositivityTheory.Rg.Rs.JExpNegGlue.aInf_comm (E : Type) [Field E] (N r : ℕ) (s t : ℝ) :
    aInf E N r s * aInf E N r t = aInf E N r t * aInf E N r s := by sorry
