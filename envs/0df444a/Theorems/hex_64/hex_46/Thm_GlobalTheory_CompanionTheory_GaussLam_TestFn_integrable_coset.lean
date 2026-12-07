-- Prove2me | Theorems.hex_64.hex_46.Thm_GlobalTheory_CompanionTheory_GaussLam_TestFn_integrable_coset
-- name    : GlobalTheory.CompanionTheory.GaussLam.TestFn.integrable_coset
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:28:04.659006+00:00
-- url     : https://prove2.me/theorems/6446a26f-11b5-56c1-bde4-1640793834fb
-- title:
--   Test Fn: integrable coset
-- statement:
--   The Test Fn construction uses the integrable coset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsSchwartzZetaSeparatingCharacter.lean#L82-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsSchwartzZetaSeparatingCharacter.lean#L82-L86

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

theorem GlobalTheory.CompanionTheory.GaussLam.TestFn.integrable_coset {V : Subgroup Fˣ} (ho : IsOpen (V : Set Fˣ)) (hc : IsCompact (V : Set Fˣ))
    (a : Fˣ) (c : ℂ) :
    Integrable ((coset (V : Set Fˣ) a).indicator fun _ => c) (multHaar F) := by sorry
