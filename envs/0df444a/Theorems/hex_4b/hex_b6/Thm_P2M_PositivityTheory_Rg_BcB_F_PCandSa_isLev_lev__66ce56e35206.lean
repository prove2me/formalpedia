-- Prove2me | Theorems.hex_4b.hex_b6.Thm_P2M_PositivityTheory_Rg_BcB_F_PCandSa_isLev_lev__66ce56e35206
-- name    : P2M_PositivityTheory_Rg_BcB_F_PCandSa_isLev_lev__66ce56e35206
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-17T23:56:09.50907+00:00
-- url     : https://prove2.me/theorems/4bb66f4f-618e-5a2a-bfd2-d7facbe593ba
-- title:
--   P2 M Positivity Theory Rg Bc B F PCand Sa is Lev lev  66ce56e35206: P2 M Positivity Theory Rg Bc B F PCand Sa is Lev lev  66ce56e35206
-- statement:
--   The P2 M Positivity Theory Rg Bc B F PCand Sa is Lev lev  66ce56e35206 construction uses the P2 M Positivity Theory Rg Bc B F PCand Sa is Lev lev  66ce56e35206 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/FrameReading/PCandSa.lean#L46-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/FrameReading/PCandSa.lean#L46-L53

import Definitions.hex_43.hex_4c.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_CandOut
import Definitions.hex_8e.hex_59.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_LocalActionPowers_FactorActionAlgebra
import Definitions.hex_d8.hex_69.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_BlkGrowth
import Definitions.hex_ec.hex_e4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_Imports
import Definitions.hex_2f.hex_d2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_PCandSa
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open PositivityTheory.Rg.BcB.SpectralAccumulation (Tr pairSpace)
open PositivityTheory.Rg.BcB.One PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.BcB.F.RS
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F
attribute [local instance] borelG borelF borelA GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory.Rg.BcB.F.PCandSa
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem P2M_PositivityTheory_Rg_BcB_F_PCandSa_isLev_lev__66ce56e35206 {n a : ℕ} (d : LocData E n) (hd : d.Ok) (ha : a ≤ n) : Tail.IsLev (d.lev₂ a) := by sorry

alias «PositivityTheory».«Rg».«BcB».«F».«PCandSa».«isLev_lev₂» := P2M_PositivityTheory_Rg_BcB_F_PCandSa_isLev_lev__66ce56e35206
