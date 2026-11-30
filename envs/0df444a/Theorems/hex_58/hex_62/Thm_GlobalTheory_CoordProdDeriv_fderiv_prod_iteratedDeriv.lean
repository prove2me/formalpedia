-- Prove2me | Theorems.hex_58.hex_62.Thm_GlobalTheory_CoordProdDeriv_fderiv_prod_iteratedDeriv
-- name    : GlobalTheory.CoordProdDeriv.fderiv_prod_iteratedDeriv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:41:25.613355+00:00
-- url     : https://prove2.me/theorems/5862748c-15dc-4a42-b06e-e0dac803f12f
-- title:
--   Coord Prod Deriv: fderiv prod iterated Deriv
-- statement:
--   The Coord Prod Deriv construction uses the fderiv prod iterated Deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IteratedFDerivProdCoordAt.lean#L14-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IteratedFDerivProdCoordAt.lean#L14-L39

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

theorem GlobalTheory.CoordProdDeriv.fderiv_prod_iteratedDeriv {g : ℕ} (f : Fin g → ℂ → ℂ) (hf : ∀ i, Differentiable ℂ (f i))
    (n : Fin g → ℕ) (z : Fin g → ℂ) :
    HasFDerivAt (fun z : Fin g → ℂ => ∏ i, iteratedDeriv (n i) (f i) (z i))
      (∑ a : Fin g, (∏ i, iteratedDeriv (n i + if a = i then 1 else 0) (f i) (z i)) •
        (ContinuousLinearMap.proj a : (Fin g → ℂ) →L[ℂ] ℂ)) z := by sorry
