-- Prove2me | Theorems.hex_a0.hex_5e.Thm_GlobalTheory_DomBal_exists_real_ext
-- name    : GlobalTheory.DomBal.exists_real_ext
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:11:36.368751+00:00
-- url     : https://prove2.me/theorems/a05e23a9-b9d8-5c34-914f-374c356a8f49
-- title:
--   Dom Bal: exists real ext
-- statement:
--   The Dom Bal construction uses the exists real ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DominatesLinearFormsOnBalancedFormsCm.lean#L208-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DominatesLinearFormsOnBalancedFormsCm.lean#L208-L223

import Mathlib
import Definitions.hex_c0.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEqAddOfRedVEq
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DominatesLinearFormsOnBalancedFormsCm
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan Matrix Polynomial
open GlobalTheory GlobalTheory.DomBal

theorem GlobalTheory.DomBal.exists_real_ext {n : ℕ} (L : Matrix (Fin n) (Fin n) ℤ →ₗ[ℤ] ℤ) :
    ∃ Λ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ, ∀ Y : Matrix (Fin n) (Fin n) ℤ, Λ (Y.map (Int.cast : ℤ → ℝ)) = (L Y : ℝ) := by sorry
