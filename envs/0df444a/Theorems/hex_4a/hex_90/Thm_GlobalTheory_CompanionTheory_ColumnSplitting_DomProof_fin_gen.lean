-- Prove2me | Theorems.hex_4a.hex_90.Thm_GlobalTheory_CompanionTheory_ColumnSplitting_DomProof_fin_gen
-- name    : GlobalTheory.CompanionTheory.ColumnSplitting.DomProof.fin_gen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T18:54:56.429981+00:00
-- url     : https://prove2.me/theorems/4a90fcf5-a85d-5ede-a6c3-d68d423009a5
-- title:
--   Dom Proof: fin gen
-- statement:
--   The Dom Proof construction uses the fin gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FundamentalDomainProperty.lean#L206-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FundamentalDomainProperty.lean#L206-L237

import Mathlib
import Definitions.hex_eb.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SigmaFiniteParameterProductMeasure
import Definitions.hex_19.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsClopenCompactNbhdZero
import Definitions.hex_9e.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainProperty
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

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
open IsDedekindDomain NumberField
open GlobalTheory.RegSch (ikS projS Lvl)
open PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
open GlobalTheory.CompanionTheory.ColumnSplitting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ColumnSplitting GlobalTheory.CompanionTheory.ColumnSplitting.DomProof

theorem GlobalTheory.CompanionTheory.ColumnSplitting.DomProof.fin_gen {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [AddCommGroup Y] [IsTopologicalAddGroup Y]
    (Pr : X → Y) (hPc : Continuous Pr) (U : Set Y) (hUc : IsClopen U) (hUk : IsCompact U) (h0 : (0 : Y) ∈ U)
    (g : X → ℂ) (hg : g ∈ WeilM.SB X) :
    ∃ G ∈ WeilM.SB Y, (∀ y, 0 ≤ (G y).re ∧ (G y).im = 0) ∧ ∀ x, ‖g x‖ ≤ (G (Pr x)).re := by sorry
