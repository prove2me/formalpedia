-- Prove2me | Theorems.hex_68.hex_e5.Thm_UpperTheory_BaseChangeIdentities_GelfandReading_pInfMatch
-- name    : UpperTheory.BaseChangeIdentities.GelfandReading.pInfMatch
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:23:58.216988+00:00
-- url     : https://prove2.me/theorems/68e50752-ac1c-5f0f-9383-289acbd4bba8
-- title:
--   Gelfand Reading: p Inf Match
-- statement:
--   The Gelfand Reading construction uses the p Inf Match property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/BaseChangeIdentities/FrameMatching/GelfandReading/PInfMatch.lean#L21-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/BaseChangeIdentities/FrameMatching/GelfandReading/PInfMatch.lean#L21-L31

import Definitions.hex_3a.hex_91.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_FrameMatching_GelfandReading_InfMatchOf
import Definitions.hex_3e.hex_04.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_FrameMatching_GelfandReading_PInfMatch
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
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
open PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
open PositivityTheory.Rg.BcB.One PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcB.SpectralAccumulation
open PositivityTheory.Rg.BcN.F2 PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.BcB.F
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] PositivityTheory.Rg.BcB.F.borelG PositivityTheory.Rg.BcB.F.borelF PositivityTheory.Rg.BcB.F.borelA GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem UpperTheory.BaseChangeIdentities.GelfandReading.pInfMatch :
    UpperTheory.BaseChangeIdentities.GelfandReading.InfMatchOf := by sorry
