-- Prove2me | Theorems.hex_d4.hex_da.Thm_GlobalTheory_CompanionTheory_GaussLam_TestFn_zeta_test
-- name    : GlobalTheory.CompanionTheory.GaussLam.TestFn.zeta_test
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:28:29.750068+00:00
-- url     : https://prove2.me/theorems/d4dab83b-c47b-5c81-a097-1a9c25b28325
-- title:
--   Test Fn: zeta test
-- statement:
--   The Test Fn construction uses the zeta test property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsSchwartzZetaSeparatingCharacter.lean#L95-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsSchwartzZetaSeparatingCharacter.lean#L95-L130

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

theorem GlobalTheory.CompanionTheory.GaussLam.TestFn.zeta_test {V : Subgroup Fˣ} (ho : IsOpen (V : Set Fˣ)) (hc : IsCompact (V : Set Fˣ))
    (hV0 : V ≤ unitFiltrationUnits F 0) {χ : Fˣ →* ℂˣ} (hVχ : V ≤ χ.ker) (t : Fˣ) :
    localZeta (fun x => ind (V : Set Fˣ) 1 x -
        ((modulus (t : F) : ℝ) : ℂ) ^ (-(1 / 2) : ℂ) * ind (V : Set Fˣ) t x) χ (1 / 2) =
      ((multHaar F).real (V : Set Fˣ) : ℂ) * (1 - ((χ t : ℂˣ) : ℂ)) := by sorry
