-- Prove2me | Theorems.hex_55.hex_16.Thm_P2M_PositivityTheory_Rg_Sw_Glob_PlaceFactsH_mat_mul__5ceda580ba0d
-- name    : P2M_PositivityTheory_Rg_Sw_Glob_PlaceFactsH_mat_mul__5ceda580ba0d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:56:22.732263+00:00
-- url     : https://prove2.me/theorems/551681ce-6747-5944-af75-6d1aa42d5ce3
-- title:
--   P2 M Positivity Theory Rg Sw Glob Place Facts H mat mul  5ceda580ba0d: P2 M Positivity Theory Rg Sw Glob Place Facts H mat mul  5ceda580ba0d
-- statement:
--   The P2 M Positivity Theory Rg Sw Glob Place Facts H mat mul  5ceda580ba0d construction uses the P2 M Positivity Theory Rg Sw Glob Place Facts H mat mul  5ceda580ba0d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/PlaceFacts.lean#L29-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/PlaceFacts.lean#L29-L29

import Definitions.hex_00.hex_eb.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_FourierZeroN
import Definitions.hex_01.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AtTauExUniqueHolds
import Definitions.hex_a8.hex_82.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_PlaceFacts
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
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC Formalism.MainNotions.StandardLattice
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
variable {D : D7} {n : ℕ}
open PositivityTheory.Rg.Sw.Glob.PlaceFactsH

theorem P2M_PositivityTheory_Rg_Sw_Glob_PlaceFactsH_mat_mul__5ceda580ba0d (g h : G D n) : mat (g * h) = mat g * mat h := by sorry

alias «PositivityTheory».«Rg».«Sw».«Glob».«PlaceFactsH».«mat_mul'» := P2M_PositivityTheory_Rg_Sw_Glob_PlaceFactsH_mat_mul__5ceda580ba0d
