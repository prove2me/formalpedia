-- Prove2me | Theorems.hex_67.hex_8f.Thm_GlobalTheory_CoordProdDeriv_iteratedFDeriv_prod_coord
-- name    : GlobalTheory.CoordProdDeriv.iteratedFDeriv_prod_coord
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:52:52.657857+00:00
-- url     : https://prove2.me/theorems/678f74bc-6863-4662-96d1-6492bf7d7b65
-- title:
--   Coord Prod Deriv: iterated FDeriv prod coord
-- statement:
--   The Coord Prod Deriv construction uses the iterated FDeriv prod coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IteratedFDerivProdCoordAt.lean#L75-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IteratedFDerivProdCoordAt.lean#L75-L80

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

theorem GlobalTheory.CoordProdDeriv.iteratedFDeriv_prod_coord :
    ∀ (g k : ℕ) (f : Fin g → ℂ → ℂ) (ys : Fin k → Fin g → ℂ), (∀ i, Differentiable ℂ (f i)) →
      iteratedFDeriv ℂ k (fun z : Fin g → ℂ => ∏ i, f i (z i)) 0 ys
        = ∑ σ : Fin k → Fin g, (∏ j, ys j (σ j)) *
          ∏ i, iteratedDeriv (Finset.univ.filter (fun j => σ j = i)).card (f i) 0 := by sorry
