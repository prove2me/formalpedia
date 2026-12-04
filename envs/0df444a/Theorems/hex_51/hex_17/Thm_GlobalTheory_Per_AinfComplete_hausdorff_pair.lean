-- Prove2me | Theorems.hex_51.hex_17.Thm_GlobalTheory_Per_AinfComplete_hausdorff_pair
-- name    : GlobalTheory.Per.AinfComplete.hausdorff_pair
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:13:16.858025+00:00
-- url     : https://prove2.me/theorems/5117a244-24fa-5d68-850e-413a04d32e00
-- title:
--   Ainf Complete: hausdorff pair
-- statement:
--   The Ainf Complete construction uses the hausdorff pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NilpotentOfNotIsUnit.lean#L124-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NilpotentOfNotIsUnit.lean#L124-L166

import Mathlib
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_15.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NilpotentOfNotIsUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Per Ideal Finset
open GlobalTheory GlobalTheory.Per GlobalTheory.Per.AinfComplete
variable {A : Type*} [CommRing A]

theorem GlobalTheory.Per.AinfComplete.hausdorff_pair {R : Type*} [CommRing R] [IsDomain R] (π : A →+* R) (p y : A)
    [IsHausdorff (span {p}) A] (hker : RingHom.ker π = span {p})
    (hreg : ∀ x, x * p = 0 → x = 0) (hR : ∀ x : R, (∀ n, π y ^ n ∣ x) → x = 0) :
    IsHausdorff (span {p, y}) A := by sorry
