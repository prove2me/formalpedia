-- Prove2me | Theorems.hex_91.hex_57.Thm_GlobalTheory_SplittingAlgebra_coeff_prod_apply
-- name    : GlobalTheory.SplittingAlgebra.coeff_prod_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:01:33.253558+00:00
-- url     : https://prove2.me/theorems/91577403-5edd-4bd5-874c-17aa7a1692e1
-- title:
--   Splitting Algebra: coeff prod apply
-- statement:
--   The Splitting Algebra construction uses the coeff prod apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsMonomialsSpan.lean#L109-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsMonomialsSpan.lean#L109-L113

import Mathlib
import Definitions.hex_0e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMonomialsSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open Polynomial
open GlobalTheory GlobalTheory.SplittingAlgebra

theorem GlobalTheory.SplittingAlgebra.coeff_prod_apply {O I : Type} [CommRing O] {t : ℕ} (y : Fin t → I → O) (i : I) (j : ℕ) :
    (∏ c, (X - C (y c))).coeff j i = (∏ c, (X - C (y c i))).coeff j := by sorry
