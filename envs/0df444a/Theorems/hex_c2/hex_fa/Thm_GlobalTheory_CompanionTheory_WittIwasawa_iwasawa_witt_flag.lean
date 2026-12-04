-- Prove2me | Theorems.hex_c2.hex_fa.Thm_GlobalTheory_CompanionTheory_WittIwasawa_iwasawa_witt_flag
-- name    : GlobalTheory.CompanionTheory.WittIwasawa.iwasawa_witt_flag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:48:41.254362+00:00
-- url     : https://prove2.me/theorems/c2fa939e-687a-5d1f-8ca7-0f44e48df030
-- title:
--   Witt Iwasawa: iwasawa witt flag
-- statement:
--   The Witt Iwasawa construction uses the iwasawa witt flag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnitaryCommuting.lean#L205-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnitaryCommuting.lean#L205-L276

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

theorem GlobalTheory.CompanionTheory.WittIwasawa.iwasawa_witt_flag : ∀ (n r : ℕ) (J P : Matrix (Fin n) (Fin n) ℂ)
    (X Y : Matrix (Fin n) (Fin r) ℂ), J.IsHermitian → IsUnit J.det → Xᴴ * J * X = 0 →
    Yᴴ * J * Y = 0 → Xᴴ * J * Y = 1 → P.PosDef → P * J⁻¹ * P = J → P * X = J * Y →
    ∀ g : Matrix (Fin n) (Fin n) ℂ, gᴴ * J * g = J →
    ∃ p k : Matrix (Fin n) (Fin n) ℂ, pᴴ * J * p = J ∧ kᴴ * J * k = J ∧ kᴴ * P * k = P ∧
      g = p * k ∧ ∃ B : Matrix (Fin r) (Fin r) ℂ, B.BlockTriangular id ∧ p * X = X * B := by sorry
