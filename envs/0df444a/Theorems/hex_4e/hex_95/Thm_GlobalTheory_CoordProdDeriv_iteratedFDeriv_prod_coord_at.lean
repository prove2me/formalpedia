-- Prove2me | Theorems.hex_4e.hex_95.Thm_GlobalTheory_CoordProdDeriv_iteratedFDeriv_prod_coord_at
-- name    : GlobalTheory.CoordProdDeriv.iteratedFDeriv_prod_coord_at
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:41:11.831935+00:00
-- url     : https://prove2.me/theorems/4e953c6b-1232-4017-8676-926ff0d81381
-- title:
--   Coord Prod Deriv: iterated FDeriv prod coord at
-- statement:
--   The Coord Prod Deriv construction uses the iterated FDeriv prod coord at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IteratedFDerivProdCoordAt.lean#L41-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IteratedFDerivProdCoordAt.lean#L41-L73

import Mathlib
import Definitions.hex_99.hex_23.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IteratedFDerivProdCoordAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open GlobalTheory GlobalTheory.CoordProdDeriv

theorem GlobalTheory.CoordProdDeriv.iteratedFDeriv_prod_coord_at {g : ℕ} (f : Fin g → ℂ → ℂ)
    (hf : ∀ i, Differentiable ℂ (f i)) (k : ℕ) :
    ∀ (ys : Fin k → Fin g → ℂ) (z : Fin g → ℂ),
      iteratedFDeriv ℂ k (fun z : Fin g → ℂ => ∏ i, f i (z i)) z ys
        = ∑ σ : Fin k → Fin g, (∏ j, ys j (σ j)) *
          ∏ i, iteratedDeriv (Finset.univ.filter (fun j => σ j = i)).card (f i) (z i) := by sorry
