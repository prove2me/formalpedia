-- Prove2me | Theorems.hex_d4.hex_eb.Thm_GlobalTheory_CompanionTheory_LvComm_tri_sum
-- name    : GlobalTheory.CompanionTheory.LvComm.tri_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T15:56:46.81152+00:00
-- url     : https://prove2.me/theorems/d4eb5833-756d-5b37-8e30-62ad32c6f976
-- title:
--   Lv Comm: tri sum
-- statement:
--   The Lv Comm construction uses the tri sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviCommuteUnipotentBoundary.lean#L301-L335
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviCommuteUnipotentBoundary.lean#L301-L335

import Mathlib
import Definitions.hex_b9.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_InjectiveDecompositionAction
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_1a.hex_f8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialBoundedSupport
import Definitions.hex_92.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwLMulSelf
import Definitions.hex_e1.hex_0f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CanonicalAnticommutationRelationsConsequence
import Definitions.hex_30.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviCommuteUnipotentBoundary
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
open Formalism.REAL (GlRel)
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LvComm
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable {lev : Fin n → ℕ}

theorem GlobalTheory.CompanionTheory.LvComm.tri_sum (l m : Lt n)
    {dec : ∀ k : Lt n, Decidable (inUU lev l ∧ inUU lev m ∧ l.2.1.2 = m.2.1.1 ∧ k.1 = xor l.1 m.1 ∧
      k.2.1.1 = l.2.1.1 ∧ k.2.1.2 = m.2.1.2)} :
    (∑ k : Lt n, @ite _ (inUU lev l ∧ inUU lev m ∧ l.2.1.2 = m.2.1.1 ∧ k.1 = xor l.1 m.1 ∧
      k.2.1.1 = l.2.1.1 ∧ k.2.1.2 = m.2.1.2) (dec k) (creL k * annL m * annL l : Module.End ℂ (Cq n V)) 0)
      = if l.2.1.2 = m.2.1.1 then
          dT lev (xor l.1 m.1) l.2.1.1 m.2.1.2 * cT lev m.1 m.2.1.1 m.2.1.2 * cT lev l.1 l.2.1.1 l.2.1.2
        else 0 := by sorry
