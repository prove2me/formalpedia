-- Prove2me | Theorems.hex_ca.hex_3f.Thm_P2M_PositivityTheory_Rg_Rsw_L_LGenK_map_one__919568dec1d1
-- name    : P2M_PositivityTheory_Rg_Rsw_L_LGenK_map_one__919568dec1d1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T20:07:38.028478+00:00
-- url     : https://prove2.me/theorems/ca3f053e-f979-5179-b596-37e5e6757a69
-- title:
--   P2 M Positivity Theory Rg Rsw L LGen K map one  919568dec1d1: P2 M Positivity Theory Rg Rsw L LGen K map one  919568dec1d1
-- statement:
--   The P2 M Positivity Theory Rg Rsw L LGen K map one  919568dec1d1 construction uses the P2 M Positivity Theory Rg Rsw L LGen K map one  919568dec1d1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LGenKG.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LGenKG.lean#L25-L26

import Definitions.hex_d6.hex_ec.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LGenKF
import Definitions.hex_26.hex_9e.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_IntegralBlockMatrixIff
import Definitions.hex_67.hex_c5.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LGenKG
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10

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
open IsDedekindDomain NumberField
open GlobalTheory.RegSch (ikS projS Lvl)
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LGenK
open Matrix
variable {D : D7} {n : ℕ}

theorem P2M_PositivityTheory_Rg_Rsw_L_LGenK_map_one__919568dec1d1 {T : Type} [CommRing T] (f : AE D →+* T) : (1 : Mx D n n).map f = 1 := by sorry

alias «PositivityTheory».«Rg».«Rsw».«L».«LGenK».«map_one'» := P2M_PositivityTheory_Rg_Rsw_L_LGenK_map_one__919568dec1d1
