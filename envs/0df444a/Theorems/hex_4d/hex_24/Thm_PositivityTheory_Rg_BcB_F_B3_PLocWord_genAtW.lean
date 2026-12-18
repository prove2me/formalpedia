-- Prove2me | Theorems.hex_4d.hex_24.Thm_PositivityTheory_Rg_BcB_F_B3_PLocWord_genAtW
-- name    : PositivityTheory.Rg.BcB.F.B3.PLocWord.genAtW
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-17T23:59:18.854481+00:00
-- url     : https://prove2.me/theorems/4d242c50-4071-5376-9811-c57d982541e5
-- title:
--   PLoc Word: gen At W
-- statement:
--   The PLoc Word construction uses the gen At W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/WordFrameBounds/PLocWord.lean#L152-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/WordFrameBounds/PLocWord.lean#L152-L160

import Definitions.hex_b0.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_WordFrameBounds_WordIdAt
import Definitions.hex_ec.hex_e4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_Imports
import Definitions.hex_76.hex_98.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_DoubleSumFinprodFactor
import Definitions.hex_23.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_WordFrameBounds_PLocWord
import Theorems.hex_e1.hex_d0.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_adj
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_3f.hex_ff.Thm_Formalism_FourierDecayAlt_P_LEx1_adj
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d2.hex_ef.Thm_Formalism_FourierDecayAlt_P_LEx2_adj
import Theorems.hex_c5.hex_78.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B3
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
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
open PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcN.F2
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.B3
attribute [local instance] borelG borelF borelA GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory.Rg.BcB.F.B3.PLocWord
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} (d : LocData E n)

theorem PositivityTheory.Rg.BcB.F.B3.PLocWord.genAtW {a : ℕ} {ha : a ≤ n} {w : Pl E} (hw : w ∈ d.B) {L : LM d.kap a (n - a)} (hL : d.IsGen a ha L) :
    AtW d w L (d.eL a) ∧ AtW d w L.adj (d.eL a) := by sorry
