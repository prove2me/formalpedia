-- Prove2me | Theorems.hex_69.hex_57.Thm_GlobalTheory_CompanionTheory_WittIwasawa_inner_halfProj
-- name    : GlobalTheory.CompanionTheory.WittIwasawa.inner_halfProj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:48:29.408917+00:00
-- url     : https://prove2.me/theorems/6957ed2b-21f4-5b32-993d-8fbfe908375e
-- title:
--   Witt Iwasawa: inner half Proj
-- statement:
--   The Witt Iwasawa construction uses the inner half Proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnitaryCommuting.lean#L32-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnitaryCommuting.lean#L32-L38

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

theorem GlobalTheory.CompanionTheory.WittIwasawa.inner_halfProj {T : V →ₗ[ℂ] V} (hT : ∀ x y, ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ)
    (hT2 : ∀ x, T (T x) = x) {s : ℂ} (hs : star s = s) (hs2 : s * s = 1) (x y : V) :
    ⟪halfProj T s x, halfProj T s y⟫_ℂ = (1 / 2 : ℂ) * (⟪x, y⟫_ℂ + s * ⟪x, T y⟫_ℂ) := by sorry
