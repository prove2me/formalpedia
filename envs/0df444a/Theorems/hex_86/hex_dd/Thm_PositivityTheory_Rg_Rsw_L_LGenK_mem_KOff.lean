-- Prove2me | Theorems.hex_86.hex_dd.Thm_PositivityTheory_Rg_Rsw_L_LGenK_mem_KOff
-- name    : PositivityTheory.Rg.Rsw.L.LGenK.mem_KOff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T17:04:09.816394+00:00
-- url     : https://prove2.me/theorems/86dd9cf5-af9a-5177-89f1-9e1d271a9ae2
-- title:
--   LGen K: mem KOff
-- statement:
--   The LGen K construction uses the mem KOff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/MulVecInt.lean#L54-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/MulVecInt.lean#L54-L88

import Definitions.hex_18.hex_a0.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_IsUnitOfComp
import Definitions.hex_aa.hex_73.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_MulVecInt
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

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
variable {D : D7} {n : ℕ}

theorem PositivityTheory.Rg.Rsw.L.LGenK.mem_KOff {D : D7} {n : ℕ} {S : Finset (Pl D)} (g : G D n) (hinf : (mat g).map (infPart D) = 1)
    (hS : ∀ v ∈ S, (mat g).map (cv D v) = 1)
    (hint : ∀ v ∉ S, ∀ i j, cv D v (mat g i j) ∈ intLoc D.host.F D.host.E v ∧
      cv D v (mat g⁻¹ i j) ∈ intLoc D.host.F D.host.E v) :
    g ∈ KOff D n S := by sorry
