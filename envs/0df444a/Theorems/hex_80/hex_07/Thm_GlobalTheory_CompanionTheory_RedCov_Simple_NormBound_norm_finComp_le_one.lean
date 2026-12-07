-- Prove2me | Theorems.hex_80.hex_07.Thm_GlobalTheory_CompanionTheory_RedCov_Simple_NormBound_norm_finComp_le_one
-- name    : GlobalTheory.CompanionTheory.RedCov.Simple.NormBound.norm_finComp_le_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:28:52.864583+00:00
-- url     : https://prove2.me/theorems/8007e037-b306-5a6a-89d3-2a4cd240e527
-- title:
--   Norm Bound: norm fin Comp le one
-- statement:
--   The Norm Bound construction uses the norm fin Comp le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactAdelicNormBounded.lean#L86-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactAdelicNormBounded.lean#L86-L90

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

theorem GlobalTheory.CompanionTheory.RedCov.Simple.NormBound.norm_finComp_le_one {y : Fin N → AF F} {v : HeightOneSpectrum (𝓞 F)}
    (h : ∀ i, (y i).2 v ∈ v.adicCompletionIntegers F) : ‖finComp v y‖ ≤ 1 := by sorry
