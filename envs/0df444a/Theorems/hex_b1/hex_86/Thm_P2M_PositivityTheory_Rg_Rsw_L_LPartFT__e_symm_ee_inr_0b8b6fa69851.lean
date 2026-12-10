-- Prove2me | Theorems.hex_b1.hex_86.Thm_P2M_PositivityTheory_Rg_Rsw_L_LPartFT__e_symm_ee_inr_0b8b6fa69851
-- name    : P2M_PositivityTheory_Rg_Rsw_L_LPartFT__e_symm_ee_inr_0b8b6fa69851
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T13:05:39.449808+00:00
-- url     : https://prove2.me/theorems/b186a7bc-a87e-5122-8efd-819908c775d5
-- title:
--   P2 M Positivity Theory Rg Rsw L LPart FT  e symm ee inr 0b8b6fa69851: P2 M Positivity Theory Rg Rsw L LPart FT  e symm ee inr 0b8b6fa69851
-- statement:
--   The P2 M Positivity Theory Rg Rsw L LPart FT  e symm ee inr 0b8b6fa69851 construction uses the P2 M Positivity Theory Rg Rsw L LPart FT  e symm ee inr 0b8b6fa69851 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/ThetaIdempotents/ThetaCoefficients/LPartFTB.lean#L116-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/ThetaIdempotents/ThetaCoefficients/LPartFTB.lean#L116-L117

import Definitions.hex_76.hex_da.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_ThetaCoefficients_LPartFTA
import Definitions.hex_19.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_ThetaCoefficients_LPartFTB
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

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
variable {n r t : ℕ}

theorem P2M_PositivityTheory_Rg_Rsw_L_LPartFT__e_symm_ee_inr_0b8b6fa69851 (hn : r + t = n) (k : Fin t) : (πe hn).symm (ee hn (Sum.inr k)) = ff hn (Sum.inl k) := by sorry

alias «PositivityTheory».«Rg».«Rsw».«L».«LPartFT».«πe_symm_ee_inr» := P2M_PositivityTheory_Rg_Rsw_L_LPartFT__e_symm_ee_inr_0b8b6fa69851
