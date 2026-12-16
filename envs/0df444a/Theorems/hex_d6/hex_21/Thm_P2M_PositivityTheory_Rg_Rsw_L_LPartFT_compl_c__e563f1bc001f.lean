-- Prove2me | Theorems.hex_d6.hex_21.Thm_P2M_PositivityTheory_Rg_Rsw_L_LPartFT_compl_c__e563f1bc001f
-- name    : P2M_PositivityTheory_Rg_Rsw_L_LPartFT_compl_c__e563f1bc001f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T17:15:12.98131+00:00
-- url     : https://prove2.me/theorems/d621736b-95c8-5384-8f5e-ed7f62ff050d
-- title:
--   P2 M Positivity Theory Rg Rsw L LPart FT compl c  e563f1bc001f: P2 M Positivity Theory Rg Rsw L LPart FT compl c  e563f1bc001f
-- statement:
--   The P2 M Positivity Theory Rg Rsw L LPart FT compl c  e563f1bc001f construction uses the P2 M Positivity Theory Rg Rsw L LPart FT compl c  e563f1bc001f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/ThetaIdempotents/ThetaCoefficients/LPartFTD.lean#L52-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/ThetaIdempotents/ThetaCoefficients/LPartFTD.lean#L52-L60

import Definitions.hex_03.hex_49.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_ThetaCoefficients_LPartFTC
import Definitions.hex_4c.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullbackSchwartzLinearIndependentStatement
import Definitions.hex_be.hex_63.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_ThetaCoefficients_LPartFTD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory.GramSchwartzFunctions.EC GlobalTheory.CompanionTheory.EisCovar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LPartFT
variable {D : D7} {n r t a : ℕ}

theorem P2M_PositivityTheory_Rg_Rsw_L_LPartFT_compl_c__e563f1bc001f (hn : r + t = n) : IsCompl (c₃ D hn) (Pm D.host.E hn) := by sorry

alias «PositivityTheory».«Rg».«Rsw».«L».«LPartFT».«compl_c₃» := P2M_PositivityTheory_Rg_Rsw_L_LPartFT_compl_c__e563f1bc001f
