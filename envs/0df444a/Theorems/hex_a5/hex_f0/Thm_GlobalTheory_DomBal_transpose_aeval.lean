-- Prove2me | Theorems.hex_a5.hex_f0.Thm_GlobalTheory_DomBal_transpose_aeval
-- name    : GlobalTheory.DomBal.transpose_aeval
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:10:31.625425+00:00
-- url     : https://prove2.me/theorems/a5f0cb59-155c-518e-9ede-f9177142e8c5
-- title:
--   Dom Bal: transpose aeval
-- statement:
--   The Dom Bal construction uses the transpose aeval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DominatesLinearFormsOnBalancedFormsCm.lean#L149-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DominatesLinearFormsOnBalancedFormsCm.lean#L149-L152

import Mathlib
import Definitions.hex_c0.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEqAddOfRedVEq
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DominatesLinearFormsOnBalancedFormsCm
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

theorem GlobalTheory.DomBal.transpose_aeval {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (p : ℝ[X]) : (aeval T p)ᵀ = aeval Tᵀ p := by sorry
