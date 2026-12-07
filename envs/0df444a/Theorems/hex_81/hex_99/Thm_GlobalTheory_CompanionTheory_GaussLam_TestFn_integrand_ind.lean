-- Prove2me | Theorems.hex_81.hex_99.Thm_GlobalTheory_CompanionTheory_GaussLam_TestFn_integrand_ind
-- name    : GlobalTheory.CompanionTheory.GaussLam.TestFn.integrand_ind
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:28:06.83248+00:00
-- url     : https://prove2.me/theorems/81990a88-dffd-5733-ac57-9206c3abd1b0
-- title:
--   Test Fn: integrand ind
-- statement:
--   The Test Fn construction uses the integrand ind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsSchwartzZetaSeparatingCharacter.lean#L58-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsSchwartzZetaSeparatingCharacter.lean#L58-L75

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

theorem GlobalTheory.CompanionTheory.GaussLam.TestFn.integrand_ind {V : Subgroup Fˣ} (hV0 : V ≤ unitFiltrationUnits F 0) {χ : Fˣ →* ℂˣ}
    (hVχ : V ≤ χ.ker) (a : Fˣ) (s : ℂ) (u : Fˣ) :
    ind (V : Set Fˣ) a u * ((χ u : ℂˣ) : ℂ) * ((modulus (u : F) : ℝ) : ℂ) ^ s =
      (coset (V : Set Fˣ) a).indicator
        (fun _ => ((χ a : ℂˣ) : ℂ) * ((modulus (a : F) : ℝ) : ℂ) ^ s) u := by sorry
