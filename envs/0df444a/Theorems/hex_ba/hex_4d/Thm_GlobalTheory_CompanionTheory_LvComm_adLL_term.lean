-- Prove2me | Theorems.hex_ba.hex_4d.Thm_GlobalTheory_CompanionTheory_LvComm_adLL_term
-- name    : GlobalTheory.CompanionTheory.LvComm.adLL_term
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:56:24.921167+00:00
-- url     : https://prove2.me/theorems/ba4dc762-0f9e-5f01-8f0a-911172e69938
-- title:
--   Lv Comm: ad LL term
-- statement:
--   The Lv Comm construction uses the ad LL term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviCommuteUnipotentBoundary.lean#L377-L418
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviCommuteUnipotentBoundary.lean#L377-L418

import Mathlib
import Definitions.hex_b9.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_InjectiveDecompositionAction
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_1a.hex_f8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialBoundedSupport
import Definitions.hex_92.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwLMulSelf
import Definitions.hex_e1.hex_0f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CanonicalAnticommutationRelationsConsequence
import Definitions.hex_30.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviCommuteUnipotentBoundary
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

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

theorem GlobalTheory.CompanionTheory.LvComm.adLL_term (hm : Monotone lev) {p q : Fin n} (hpq : lev p = lev q) (l : Lt n) :
    (∑ k : Lt n, if inUU lev l then adCL false p q l k • (creL k * annL l : Module.End ℂ (Cq n V)) else 0)
      = (if q = l.2.1.1 then dT lev l.1 p l.2.1.2 * cT lev l.1 l.2.1.1 l.2.1.2 else 0)
        - (if l.2.1.2 = p then dT lev l.1 l.2.1.1 q * cT lev l.1 l.2.1.1 l.2.1.2 else 0) := by sorry
