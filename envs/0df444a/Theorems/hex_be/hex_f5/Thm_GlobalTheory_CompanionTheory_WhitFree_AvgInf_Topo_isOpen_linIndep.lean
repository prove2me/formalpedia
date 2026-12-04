-- Prove2me | Theorems.hex_be.hex_f5.Thm_GlobalTheory_CompanionTheory_WhitFree_AvgInf_Topo_isOpen_linIndep
-- name    : GlobalTheory.CompanionTheory.WhitFree.AvgInf.Topo.isOpen_linIndep
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:04:09.364481+00:00
-- url     : https://prove2.me/theorems/bef59987-9ee1-5508-bd8f-92dcca0c9361
-- title:
--   Topo: is Open lin Indep
-- statement:
--   The Topo construction uses the is Open lin Indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GoodSetCompactLinearlyIndependent.lean#L82-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GoodSetCompactLinearlyIndependent.lean#L82-L91

import Mathlib
import Definitions.hex_62.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSplitK
import Definitions.hex_84.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GoodSetCompactLinearlyIndependent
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhitFree GlobalTheory.CompanionTheory.WhitFree.AvgInf GlobalTheory.CompanionTheory.WhitFree.AvgInf.Topo
open GlobalTheory.CompanionTheory.WhitFree.AvgInf
variable {K W : Type} [CommRing K] [TopologicalSpace K] [Fintype W]

theorem GlobalTheory.CompanionTheory.WhitFree.AvgInf.Topo.isOpen_linIndep (κ : K ≃+* (W → ℂ)) (hκ : IsHomeomorph κ) (n M : ℕ) :
    IsOpen {X : Fin n → Fin M → K | LinearIndependent K X} := by sorry
