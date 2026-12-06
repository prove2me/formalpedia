-- Prove2me | Theorems.hex_64.hex_21.Thm_PositivityTheory_Rg_Rs_JExpNegGlue_continuous_ctn
-- name    : PositivityTheory.Rg.Rs.JExpNegGlue.continuous_ctn
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T22:58:10.680652+00:00
-- url     : https://prove2.me/theorems/64214335-db8e-5201-80f6-5bb1bc0ba29c
-- title:
--   JExp Neg Glue: continuous ctn
-- statement:
--   The JExp Neg Glue construction uses the continuous ctn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/ExponentialGluing/ExpNegGlueHolds.lean#L23-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/ExponentialGluing/ExpNegGlueHolds.lean#L23-L41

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
open GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm

theorem PositivityTheory.Rg.Rs.JExpNegGlue.continuous_ctn {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N : ℕ} (r : ℕ)
    {φ : GA E N → ℂ} (hφ : Continuous φ) : Continuous (An.ctn (K := E) (n := N) r φ) := by sorry
