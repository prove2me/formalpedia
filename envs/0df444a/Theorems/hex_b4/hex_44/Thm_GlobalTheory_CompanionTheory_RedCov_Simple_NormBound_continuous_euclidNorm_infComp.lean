-- Prove2me | Theorems.hex_b4.hex_44.Thm_GlobalTheory_CompanionTheory_RedCov_Simple_NormBound_continuous_euclidNorm_infComp
-- name    : GlobalTheory.CompanionTheory.RedCov.Simple.NormBound.continuous_euclidNorm_infComp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:31:25.209939+00:00
-- url     : https://prove2.me/theorems/b444aca1-81f8-5bc0-b19a-9ab77aa66a3a
-- title:
--   Norm Bound: continuous euclid Norm inf Comp
-- statement:
--   The Norm Bound construction uses the continuous euclid Norm inf Comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactAdelicNormBounded.lean#L92-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactAdelicNormBounded.lean#L92-L95

import Mathlib
import Definitions.hex_56.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVInjective
import Definitions.hex_3c.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZeroMemBoxF
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_5c.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactAdelicNormBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.RedCov.Simple
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal
open IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.RedCov.Simple GlobalTheory.CompanionTheory.RedCov.Simple.NormBound
open GroundTheory.Automorphic.Reduction
variable {F : Type} [Field F] [NumberField F] {N : ℕ}

theorem GlobalTheory.CompanionTheory.RedCov.Simple.NormBound.continuous_euclidNorm_infComp (w : InfinitePlace F) :
    Continuous fun y : Fin N → AF F => euclidNorm (infComp w y) := by sorry
