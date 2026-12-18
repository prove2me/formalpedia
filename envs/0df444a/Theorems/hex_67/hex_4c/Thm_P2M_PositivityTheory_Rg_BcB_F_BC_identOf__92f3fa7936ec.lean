-- Prove2me | Theorems.hex_67.hex_4c.Thm_P2M_PositivityTheory_Rg_BcB_F_BC_identOf__92f3fa7936ec
-- name    : P2M_PositivityTheory_Rg_BcB_F_BC_identOf__92f3fa7936ec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T00:32:43.30265+00:00
-- url     : https://prove2.me/theorems/674c04ea-fe35-5c92-adba-a5c82614427a
-- title:
--   P2 M Positivity Theory Rg Bc B F BC ident Of  92f3fa7936ec: P2 M Positivity Theory Rg Bc B F BC ident Of  92f3fa7936ec
-- statement:
--   The P2 M Positivity Theory Rg Bc B F BC ident Of  92f3fa7936ec construction uses the P2 M Positivity Theory Rg Bc B F BC ident Of  92f3fa7936ec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/FrameReading/BlockCandidates/PIdentN.lean#L58-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/FrameReading/BlockCandidates/PIdentN.lean#L58-L82

import Definitions.hex_39.hex_cc.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_BlockCandidates_PowNeOf
import Definitions.hex_a0.hex_0e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_BlockCandidates_PIdentN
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
open PositivityTheory.Rg.BcB.One PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcB.SpectralAccumulation
open PositivityTheory.RgTw (Mat G)
open scoped Classical
set_option synthInstance.maxHeartbeats 400000
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.BC
attribute [local instance] borelG borelF borelA GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 2000000

theorem P2M_PositivityTheory_Rg_BcB_F_BC_identOf__92f3fa7936ec : IdentOf := by sorry

alias «PositivityTheory».«Rg».«BcB».«F».«BC».«identOf'» := P2M_PositivityTheory_Rg_BcB_F_BC_identOf__92f3fa7936ec
