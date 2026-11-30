-- Prove2me | Theorems.hex_d5.hex_4d.Thm_GlobalTheory_CompanionTheory_LvChain_suppL_degL_prod
-- name    : GlobalTheory.CompanionTheory.LvChain.suppL_degL_prod
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T16:01:17.014482+00:00
-- url     : https://prove2.me/theorems/d54d8570-8adc-5789-b065-d05f86317f8a
-- title:
--   Lv Chain: supp L deg L prod
-- statement:
--   The Lv Chain construction uses the supp L deg L prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InjectiveUnipotentOfRestriction.lean#L96-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InjectiveUnipotentOfRestriction.lean#L96-L116

import Mathlib
import Definitions.hex_b9.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_InjectiveDecompositionAction
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_1a.hex_f8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialBoundedSupport
import Definitions.hex_d2.hex_c4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FiniteDimInvariantSubspaceAdjointPair
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExistsOrderedCreationList
import Definitions.hex_92.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwLMulSelf
import Definitions.hex_ea.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviCommuteUnipotentBoundaryStatement
import Definitions.hex_52.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviAdjointOnChainsStatement
import Definitions.hex_74.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFiniteLeviStableChainsStatement
import Definitions.hex_eb.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviRaisingKillsTopChainStatement
import Definitions.hex_26.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundaryProdCreationLeviChainsStatement
import Definitions.hex_79.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveUnipotentOfRestriction
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.LvChain
open CompanionTheory.D.LK (Pos)
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LvChain
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.LvChain.suppL_degL_prod (P : Lt n → Prop) (l : List (Lt n)) (x : Cq n V) (j : ℕ) (hl : ∀ i ∈ l, P i)
    (hx : SuppL P x) (hd : DegL j x) :
    SuppL P (((l.map creL).prod : Module.End ℂ (Cq n V)) x) ∧
      DegL (j + l.length) (((l.map creL).prod : Module.End ℂ (Cq n V)) x) := by sorry
