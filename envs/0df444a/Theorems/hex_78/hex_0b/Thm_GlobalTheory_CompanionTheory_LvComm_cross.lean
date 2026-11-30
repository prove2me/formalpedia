-- Prove2me | Theorems.hex_78.hex_0b.Thm_GlobalTheory_CompanionTheory_LvComm_cross
-- name    : GlobalTheory.CompanionTheory.LvComm.cross
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T15:56:42.313682+00:00
-- url     : https://prove2.me/theorems/780b2832-4b71-5ff7-9f09-a6ecd1426940
-- title:
--   Lv Comm: cross
-- statement:
--   The Lv Comm construction uses the cross property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviCommuteUnipotentBoundary.lean#L28-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviCommuteUnipotentBoundary.lean#L28-L56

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
variable {R : Type} [Ring R]

theorem GlobalTheory.CompanionTheory.LvComm.cross {n : ℕ} {c d c' d' L L' : Fin n → Fin n → R} (p q : Fin n)
    (hcc : ∀ a b a' b', c a b * c' a' b' + c' a' b' * c a b = 0)
    (hcd : ∀ a b a' b', c a b * d' a' b' + d' a' b' * c a b = 0)
    (hdc : ∀ a b a' b', d a b * c' a' b' + c' a' b' * d a b = 0)
    (hdd : ∀ a b a' b', d a b * d' a' b' + d' a' b' * d a b = 0)
    (hLL : ∀ a b a' b', Commute (L a b) (L' a' b'))
    (hLc : ∀ a b a' b', Commute (L a b) (c' a' b'))
    (hLd : ∀ a b a' b', Commute (L a b) (d' a' b'))
    (hMc : ∀ a b a' b', Commute (L' a b) (c a' b'))
    (hMd : ∀ a b a' b', Commute (L' a b) (d a' b')) :
    Commute (L p q + (∑ r, d p r * c q r - ∑ r, d r q * c r p))
      ((∑ a, ∑ b, L' a b * c' a b) + ∑ a, ∑ b, ∑ e, d' a e * c' b e * c' a b) := by sorry
