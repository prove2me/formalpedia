-- Prove2me | Theorems.hex_cb.hex_29.Thm_GlobalTheory_DomBal_exists_poly_sqrt
-- name    : GlobalTheory.DomBal.exists_poly_sqrt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:03:20.368453+00:00
-- url     : https://prove2.me/theorems/cb2998a7-75c6-5507-971b-d1bf0a1f2d4d
-- title:
--   Dom Bal: exists poly sqrt
-- statement:
--   The Dom Bal construction uses the exists poly sqrt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DominatesLinearFormsOnBalancedFormsCm.lean#L154-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DominatesLinearFormsOnBalancedFormsCm.lean#L154-L206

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

theorem GlobalTheory.DomBal.exists_poly_sqrt {n : ℕ} (G B : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (hB : B.PosSemidef) :
    ∃ p : ℝ[X], (aeval (G⁻¹ * B) p)ᵀ * G * aeval (G⁻¹ * B) p = B := by sorry
