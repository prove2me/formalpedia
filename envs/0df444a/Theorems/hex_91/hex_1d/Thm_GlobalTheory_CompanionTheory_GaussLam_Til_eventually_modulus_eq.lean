-- Prove2me | Theorems.hex_91.hex_1d.Thm_GlobalTheory_CompanionTheory_GaussLam_Til_eventually_modulus_eq
-- name    : GlobalTheory.CompanionTheory.GaussLam.Til.eventually_modulus_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:28:07.34092+00:00
-- url     : https://prove2.me/theorems/911ddd40-392a-58a7-8452-582a2e0f1fde
-- title:
--   Til: eventually modulus eq
-- statement:
--   The Til construction uses the eventually modulus eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuadraticCharacterNormGroup.lean#L22-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuadraticCharacterNormGroup.lean#L22-L28

import Mathlib
import Definitions.hex_59.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GTil
import Definitions.hex_67.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuadraticCharacterNormGroup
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GaussLam GlobalTheory.CompanionTheory.GaussLam.Til
open Topology
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.GaussLam.Til.eventually_modulus_eq {x : F} (hx : x ≠ 0) : ∀ᶠ y in 𝓝 x, modulus y = modulus x := by sorry
