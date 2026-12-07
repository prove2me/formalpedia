-- Prove2me | Theorems.hex_62.hex_96.Thm_GlobalTheory_CompanionTheory_GaussLam_TestFn_integral_coset
-- name    : GlobalTheory.CompanionTheory.GaussLam.TestFn.integral_coset
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:28:07.396504+00:00
-- url     : https://prove2.me/theorems/6296e344-c151-5877-b757-bfc766e98bdc
-- title:
--   Test Fn: integral coset
-- statement:
--   The Test Fn construction uses the integral coset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsSchwartzZetaSeparatingCharacter.lean#L88-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsSchwartzZetaSeparatingCharacter.lean#L88-L93

import Mathlib
import Definitions.hex_59.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GTil
import Definitions.hex_47.hex_0e.Def_GroundTheory_LocalFields_LocalZetaGauss
import Definitions.hex_5e.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSchwartzZetaSeparatingCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GaussLam GlobalTheory.CompanionTheory.GaussLam.TestFn
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.GaussLam.TestFn.integral_coset {V : Subgroup Fˣ} (ho : IsOpen (V : Set Fˣ)) (a : Fˣ) (c : ℂ) :
    ∫ u, (coset (V : Set Fˣ) a).indicator (fun _ => c) u ∂multHaar F =
      ((multHaar F).real (V : Set Fˣ) : ℂ) * c := by sorry
