-- Prove2me | Theorems.hex_66.hex_2c.Thm_GlobalTheory_T_quadratic_character_norm_group
-- name    : GlobalTheory.T.quadratic_character_norm_group
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:31:57.363231+00:00
-- url     : https://prove2.me/theorems/662ceff6-486a-53dd-ab9e-3fd2e702bb5b
-- title:
--   T: quadratic character norm group
-- statement:
--   The T construction uses the quadratic character norm group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuadraticCharacterNormGroupStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuadraticCharacterNormGroupStatement.lean#L7-L8

import Mathlib
import Definitions.hex_67.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuadraticCharacterNormGroup
import Definitions.hex_59.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GTil
import Definitions.hex_eb.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuadraticCharacterNormGroupStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.quadratic_character_norm_group : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [MeasurableSpace E] [BorelSpace E] [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E] [Fact (Module.finrank F E = 2)] (η : Fˣ →* ℂˣ), Continuous η → (∀ a : Fˣ, ((η a : ℂˣ) : ℂ) = nsg E (a : F)) → ∀ g : F → ℂ, g ∈ schwartzBruhat F → g 0 = 0 → GlobalTheory.CompanionTheory.GaussLam.gTil E g ∈ schwartzBruhat F ∧ ∀ c : Fˣ →* ℂˣ, localZeta (GlobalTheory.CompanionTheory.GaussLam.gTil E g) c (1 / 2) = ((c (-1) : ℂˣ) : ℂ) * localZeta g (η * c⁻¹) (1 / 2) := by sorry
