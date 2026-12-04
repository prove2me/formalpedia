-- Prove2me | Theorems.hex_7a.hex_55.Thm_GlobalTheory_CompanionTheory_WittIwasawa_exists_mem_K
-- name    : GlobalTheory.CompanionTheory.WittIwasawa.exists_mem_K
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:19:30.286799+00:00
-- url     : https://prove2.me/theorems/7a55ffc9-4345-5b1d-912b-7a4cddd465f0
-- title:
--   Witt Iwasawa: exists mem K
-- statement:
--   The Witt Iwasawa construction uses the exists mem K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnitaryCommuting.lean#L145-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnitaryCommuting.lean#L145-L203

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

theorem GlobalTheory.CompanionTheory.WittIwasawa.exists_mem_K {n r : ℕ} (J P : Matrix (Fin n) (Fin n) ℂ) (X X' : Matrix (Fin n) (Fin r) ℂ)
    (hJ : J.IsHermitian) (hJu : IsUnit J.det) (hP : P.PosDef) (hPJ : P * J⁻¹ * P = J)
    (h1 : Xᴴ * P * X = X'ᴴ * P * X') (h2 : Xᴴ * J * X = X'ᴴ * J * X') :
    ∃ m mi : Matrix (Fin n) (Fin n) ℂ, m * mi = 1 ∧ mi * m = 1 ∧ mᴴ * J * m = J ∧
      mᴴ * P * m = P ∧ m * X = X' := by sorry
