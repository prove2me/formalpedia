-- Prove2me | Theorems.hex_5d.hex_83.Thm_P2M_GlobalTheory_CompanionTheory_ResMu_abs_pos__78647a3b46f6
-- name    : P2M_GlobalTheory_CompanionTheory_ResMu_abs_pos__78647a3b46f6
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:59:51.643757+00:00
-- url     : https://prove2.me/theorems/5d83d333-1d3f-5be4-b7bb-c054151f198e
-- title:
--   P2 M Global Theory Companion Theory Res Mu abs pos  78647a3b46f6: P2 M Global Theory Companion Theory Res Mu abs pos  78647a3b46f6
-- statement:
--   The P2 M Global Theory Companion Theory Res Mu abs pos  78647a3b46f6 construction uses the P2 M Global Theory Companion Theory Res Mu abs pos  78647a3b46f6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EventuallySmall.lean#L32-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EventuallySmall.lean#L32-L33

import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_ce.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelParabolicUnnMatrixBlockUpperTriangular
import Definitions.hex_41.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EventuallySmall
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
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ResMu
open Set GlobalTheory.Eis
variable {D : D7} {p : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_ResMu_abs_pos__78647a3b46f6 (u : (AE D)ˣ) : 0 < absA D u := by sorry

alias «GlobalTheory».«CompanionTheory».«ResMu».«abs_pos'» := P2M_GlobalTheory_CompanionTheory_ResMu_abs_pos__78647a3b46f6
