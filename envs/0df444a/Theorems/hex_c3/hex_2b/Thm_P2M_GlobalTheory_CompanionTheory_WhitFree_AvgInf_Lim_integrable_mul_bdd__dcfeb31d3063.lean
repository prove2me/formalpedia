-- Prove2me | Theorems.hex_c3.hex_2b.Thm_P2M_GlobalTheory_CompanionTheory_WhitFree_AvgInf_Lim_integrable_mul_bdd__dcfeb31d3063
-- name    : P2M_GlobalTheory_CompanionTheory_WhitFree_AvgInf_Lim_integrable_mul_bdd__dcfeb31d3063
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:06:57.575162+00:00
-- url     : https://prove2.me/theorems/c32b9ade-58e0-502d-bdc3-aa14602c8ce6
-- title:
--   P2 M Global Theory Companion Theory Whit Free Avg Inf Lim integrable mul bdd  dcfeb31d3063: P2 M Global Theory Companion Theory Whit Free Avg Inf Lim integrable mul bdd  dcfeb31d3063
-- statement:
--   The P2 M Global Theory Companion Theory Whit Free Avg Inf Lim integrable mul bdd  dcfeb31d3063 construction uses the P2 M Global Theory Companion Theory Whit Free Avg Inf Lim integrable mul bdd  dcfeb31d3063 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DisintegrationAlongContinuousQuotientMap.lean#L85-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DisintegrationAlongContinuousQuotientMap.lean#L85-L89

import Mathlib
import Definitions.hex_62.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSplitK
import Definitions.hex_05.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DisintegrationAlongContinuousQuotientMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.SiegelND
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WhitFree
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhitFree GlobalTheory.CompanionTheory.WhitFree.AvgInf GlobalTheory.CompanionTheory.WhitFree.AvgInf.Lim
open Filter Topology

theorem P2M_GlobalTheory_CompanionTheory_WhitFree_AvgInf_Lim_integrable_mul_bdd__dcfeb31d3063 {α 𝕜 : Type} [MeasurableSpace α] [NormedRing 𝕜] {ρ : Measure α} {a b : α → 𝕜}
    (ha : Integrable a ρ) (hb : AEStronglyMeasurable b ρ) {C : ℝ} (hC : ∀ x, ‖b x‖ ≤ C) :
    Integrable (fun x => a x * b x) ρ := by sorry

alias «GlobalTheory».«CompanionTheory».«WhitFree».«AvgInf».«Lim».«integrable_mul_bdd'» := P2M_GlobalTheory_CompanionTheory_WhitFree_AvgInf_Lim_integrable_mul_bdd__dcfeb31d3063
