-- Prove2me | Theorems.hex_8c.hex_e4.Thm_GlobalTheory_CompanionTheory_WittIwasawa_exists_half
-- name    : GlobalTheory.CompanionTheory.WittIwasawa.exists_half
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:19:49.891547+00:00
-- url     : https://prove2.me/theorems/8ce46edb-a1c2-5b5c-b7a1-aff851752367
-- title:
--   Witt Iwasawa: exists half
-- statement:
--   The Witt Iwasawa construction uses the exists half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnitaryCommuting.lean#L42-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnitaryCommuting.lean#L42-L72

import Mathlib
import Definitions.hex_b5.hex_da.Def_GroundTheory_AutomorphicForms_RealGroupsIwasawa
import Definitions.hex_08.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyPfLoc
import Definitions.hex_68.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnitaryCommuting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WittIwasawa
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable [FiniteDimensional ℂ V]

theorem GlobalTheory.CompanionTheory.WittIwasawa.exists_half {α : Type*} {T : V →ₗ[ℂ] V} (hT : ∀ x y, ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ)
    (hT2 : ∀ x, T (T x) = x) {s : ℂ} (hs : star s = s) (hs2 : s * s = 1) (f g : α → V)
    (h1 : ∀ a b, ⟪f a, f b⟫_ℂ = ⟪g a, g b⟫_ℂ)
    (h2 : ∀ a b, ⟪f a, T (f b)⟫_ℂ = ⟪g a, T (g b)⟫_ℂ) :
    ∃ v : V →ₗ[ℂ] V, (∀ x y, ⟪v x, v y⟫_ℂ = ⟪halfProj T s x, halfProj T s y⟫_ℂ) ∧
      (∀ x, T (v x) = s • v x) ∧ (∀ x, v (T x) = s • v x) ∧
      ∀ a, v (f a) = halfProj T s (g a) := by sorry
