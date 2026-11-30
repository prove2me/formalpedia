-- Prove2me | Theorems.hex_ad.hex_96.Thm_GlobalTheory_T_laurentSeries_adapted_basis_coords_vanish_beyond_finrank
-- name    : GlobalTheory.T.laurentSeries_adapted_basis_coords_vanish_beyond_finrank
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T02:52:02.801559+00:00
-- url     : https://prove2.me/theorems/ad965c77-37bd-58a1-a7f0-b360b5712687
-- title:
--   T: laurent Series adapted basis coords vanish beyond finrank
-- statement:
--   The T construction uses the laurent Series adapted basis coords vanish beyond finrank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LaurentSeriesAdaptedBasisCoordsVanishBeyondFinraStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LaurentSeriesAdaptedBasisCoordsVanishBeyondFinraStatement.lean#L6-L7

import Mathlib
import Definitions.hex_dd.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentSeriesAdaptedBasisCoordsVanishBeyondFinra
import Mathlib
import Definitions.hex_cd.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentSeriesAdaptedBasisCoordsVanishBeyondFinraStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.laurentSeries_adapted_basis_coords_vanish_beyond_finrank : ∀ (F : Type) [Field F] (n : ℕ) (W : Submodule (LaurentSeries F) (Fin n → LaurentSeries F)) (g : (Matrix (Fin n) (Fin n) (PowerSeries F))ˣ), (∀ j : Fin n, (j : ℕ) < Module.finrank (LaurentSeries F) W → (fun a => (((g : Matrix (Fin n) (Fin n) (PowerSeries F)) a j : PowerSeries F) : LaurentSeries F)) ∈ W) → ∀ y : Fin n → PowerSeries F, (fun a => ((y a : PowerSeries F) : LaurentSeries F)) ∈ W → ∀ a : Fin n, Module.finrank (LaurentSeries F) W ≤ (a : ℕ) → (((g⁻¹ : (Matrix (Fin n) (Fin n) (PowerSeries F))ˣ) : Matrix (Fin n) (Fin n) (PowerSeries F)).mulVec y) a = 0 := by sorry
