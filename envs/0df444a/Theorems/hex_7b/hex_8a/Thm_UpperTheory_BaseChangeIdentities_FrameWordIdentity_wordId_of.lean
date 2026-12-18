-- Prove2me | Theorems.hex_7b.hex_8a.Thm_UpperTheory_BaseChangeIdentities_FrameWordIdentity_wordId_of
-- name    : UpperTheory.BaseChangeIdentities.FrameWordIdentity.wordId_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T23:47:17.297483+00:00
-- url     : https://prove2.me/theorems/7b8a0ec8-785b-5b3a-ba36-1ebe4eeb8372
-- title:
--   Frame Word Identity: word Id of
-- statement:
--   The Frame Word Identity construction uses the word Id of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/BaseChangeIdentities/FrameMatching/HeckeWordBounds/FrameWordLengthEqOneOfHyp.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/BaseChangeIdentities/FrameMatching/HeckeWordBounds/FrameWordLengthEqOneOfHyp.lean#L24-L27

import Definitions.hex_ee.hex_18.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_FrameMatching_HeckeWordBounds_HeckeLevelWordBase
import Definitions.hex_4a.hex_d8.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_FrameMatching_HeckeWordBounds_FrameWordLengthEqOneOfHyp
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_c5.hex_78.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B3
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
open PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.B3 PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcN.F2
open UpperTheory UpperTheory.BaseChangeIdentities UpperTheory.BaseChangeIdentities.FrameWordIdentity
attribute [local instance] borelG borelF borelA GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem UpperTheory.BaseChangeIdentities.FrameWordIdentity.wordId_of (h1 : TestWord) (h2 : TraceWord) : WordId := by sorry
