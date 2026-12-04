-- Prove2me | Theorems.hex_5a.hex_62.Thm_P2M_PositivityTheory_Rg_Sw_Glob_LocCellA_map_neg_one__cb1f2b0eb481
-- name    : P2M_PositivityTheory_Rg_Sw_Glob_LocCellA_map_neg_one__cb1f2b0eb481
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:09:12.477331+00:00
-- url     : https://prove2.me/theorems/5a62366a-1830-53f6-8f1b-dc4ebb55fea0
-- title:
--   P2 M Positivity Theory Rg Sw Glob Loc Cell A map neg one  cb1f2b0eb481: P2 M Positivity Theory Rg Sw Glob Loc Cell A map neg one  cb1f2b0eb481
-- statement:
--   The P2 M Positivity Theory Rg Sw Glob Loc Cell A map neg one  cb1f2b0eb481 construction uses the P2 M Positivity Theory Rg Sw Glob Loc Cell A map neg one  cb1f2b0eb481 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/LocCellA.lean#L41-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/LocCellA.lean#L41-L44

import Definitions.hex_5c.hex_d0.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocCellSt
import Definitions.hex_15.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_InfAdeleTensorBijective
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAdeleRingTensorEquivInfiniteProdFinite
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_c9.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocCellA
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
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC
open NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.LocCellA

theorem P2M_PositivityTheory_Rg_Sw_Glob_LocCellA_map_neg_one__cb1f2b0eb481 {R S : Type} [Ring R] [Ring S] {n : ℕ} (f : R →+* S) :
    (-1 : Matrix (Fin n) (Fin n) R).map f = -1 := by sorry

alias «PositivityTheory».«Rg».«Sw».«Glob».«LocCellA».«map_neg_one'» := P2M_PositivityTheory_Rg_Sw_Glob_LocCellA_map_neg_one__cb1f2b0eb481
