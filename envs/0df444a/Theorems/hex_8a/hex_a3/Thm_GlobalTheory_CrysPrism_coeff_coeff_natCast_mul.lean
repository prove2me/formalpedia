-- Prove2me | Theorems.hex_8a.hex_a3.Thm_GlobalTheory_CrysPrism_coeff_coeff_natCast_mul
-- name    : GlobalTheory.CrysPrism.coeff_coeff_natCast_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:21:56.470768+00:00
-- url     : https://prove2.me/theorems/8aa3f6f2-b2d8-556a-84d3-4624b697f209
-- title:
--   Crys Prism: coeff coeff nat Cast mul
-- statement:
--   The Crys Prism construction uses the coeff coeff nat Cast mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusCongrOfFiniteOfLocalDividedPower.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusCongrOfFiniteOfLocalDividedPower.lean#L9-L11

import Mathlib
import Definitions.hex_06.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffOfW
import Definitions.hex_4d.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusCongrOfFiniteOfLocalDividedPower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Filter GlobalTheory.CrysPrism
open scoped Formalism.Per
open GlobalTheory GlobalTheory.CrysPrism

theorem GlobalTheory.CrysPrism.coeff_coeff_natCast_mul {K : Type} [CommRing K] (m i n : ℕ) (G : K⟦X⟧⟦X⟧) :
    coeff n (coeff i ((m : K⟦X⟧⟦X⟧) * G)) = (m : K) * coeff n (coeff i G) := by sorry
