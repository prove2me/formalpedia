-- Prove2me | Theorems.hex_63.hex_7d.Thm_GlobalTheory_CompanionTheory_LvChain_BdProdL_adS_creL
-- name    : GlobalTheory.CompanionTheory.LvChain.BdProdL.adS_creL
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T15:56:40.06132+00:00
-- url     : https://prove2.me/theorems/637d0878-c46e-593a-8771-4caff5a95536
-- title:
--   Bd Prod L: ad S cre L
-- statement:
--   The Bd Prod L construction uses the ad S cre L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BoundaryProdCreationLeviChains.lean#L161-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BoundaryProdCreationLeviChains.lean#L161-L179

import Mathlib
import Definitions.hex_b9.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_InjectiveDecompositionAction
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_1a.hex_f8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialBoundedSupport
import Definitions.hex_92.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwLMulSelf
import Definitions.hex_fb.hex_a3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_BoundaryCreationAnticommutator
import Definitions.hex_16.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundaryProdCreationLeviChains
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LvChain GlobalTheory.CompanionTheory.LvChain.BdProdL
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
open Classical

theorem GlobalTheory.CompanionTheory.LvChain.BdProdL.adS_creL (S : Lt n → Prop) (s : Bool) (p q : Fin n) (g : Lt n) :
    (adS S s p q * creL g - creL g * adS S s p q : Module.End ℂ (Cq n V)) =
      if S g then ∑ k : Lt n, adCL s p q g k • creL k else 0 := by sorry
