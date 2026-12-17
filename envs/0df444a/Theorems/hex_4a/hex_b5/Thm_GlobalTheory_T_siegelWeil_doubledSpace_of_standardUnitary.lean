-- Prove2me | Theorems.hex_4a.hex_b5.Thm_GlobalTheory_T_siegelWeil_doubledSpace_of_standardUnitary
-- name    : GlobalTheory.T.siegelWeil_doubledSpace_of_standardUnitary
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:21:44.569086+00:00
-- url     : https://prove2.me/theorems/4ab528df-fc97-5605-8271-5d90af5c89aa
-- title:
--   T: siegel Weil doubled Space of standard Unitary
-- statement:
--   The T construction uses the siegel Weil doubled Space of standard Unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SiegelWeilDoubledSpaceOfStandardUnitaryStatement.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SiegelWeilDoubledSpaceOfStandardUnitaryStatement.lean#L14-L15

import Mathlib
import Definitions.hex_cd.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelWeilDoubledSpaceOfStandardUnitary
import Definitions.hex_c3.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HalfData
import Definitions.hex_96.hex_4e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelWeilUnitaryConvergent_6cdf70ad939a5ece
import Definitions.hex_d7.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelWeilDoubledSpaceOfStandardUnitaryStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ComplexConjugate TensorProduct ContDiff
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.Core.Rk.SWLaw GlobalTheory.Core.Rk.SW GlobalTheory.StdUnn
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (RealMat IsFockVec)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (swSec sZero)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.siegelWeil_doubledSpace_of_standardUnitary : GlobalTheory.Published.SiegelWeilUnitarySchrodinger → GlobalTheory.Published.SiegelWeilUnitaryConvergent := by sorry
