-- Prove2me | Theorems.hex_d5.hex_ab.Thm_GlobalTheory_EtaleUnif_exists_poly_simple_zero
-- name    : GlobalTheory.EtaleUnif.exists_poly_simple_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:07:46.37878+00:00
-- url     : https://prove2.me/theorems/d5abf5f1-c1ea-55ae-b12c-61fcf66f4d59
-- title:
--   Etale Unif: exists poly simple zero
-- statement:
--   The Etale Unif construction uses the exists poly simple zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaximalIdealGeneratedByPoly.lean#L50-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaximalIdealGeneratedByPoly.lean#L50-L68

import Mathlib
import Definitions.hex_14.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemChart
import Definitions.hex_7c.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalIdealGeneratedByPoly
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.EtaleUnif
open Polynomial

theorem GlobalTheory.EtaleUnif.exists_poly_simple_zero {k : Type} [CommRing k] (σ : k →+* ℂ)
    (hσ : Function.Injective σ) (w : ℂ) :
    ∃ P : k[X], P.eval₂ σ w = 0 ∧ (P = 0 ∨ P.derivative.eval₂ σ w ≠ 0) ∧
      ∀ g : k[X], g.eval₂ σ w = 0 → ∃ d : k, d ≠ 0 ∧ ∃ h : k[X], C d * g = P * h := by sorry
