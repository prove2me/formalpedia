-- Prove2me | Theorems.hex_85.hex_bb.Thm_GlobalTheory_T_exists_ringHom_of_idempotent_surjective_family
-- name    : GlobalTheory.T.exists_ringHom_of_idempotent_surjective_family
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:31:07.095268+00:00
-- url     : https://prove2.me/theorems/85bbf776-19b7-5934-93b7-5092eac6811e
-- title:
--   T: exists ring Hom of idempotent surjective family
-- statement:
--   The T construction uses the exists ring Hom of idempotent surjective family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsDiagonalRingHomOfLetterwiseReductionsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsDiagonalRingHomOfLetterwiseReductionsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_c9.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDiagonalRingHomOfLetterwiseReductions
import Definitions.hex_a8.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardLeOfSpan
import Definitions.hex_dc.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDiagonalRingHomOfLetterwiseReductionsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps GlobalTheory.Present GlobalTheory.RedFun Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_ringHom_of_idempotent_surjective_family : ∀ (I E F R : Type) [Fintype I] [CommRing E] [CommRing F] [CommRing R] (e : I → E), (∀ i, e i * e i = e i) → (∀ i j, i ≠ j → e i * e j = 0) → ∑ i, e i = 1 → ∀ (p : I → (E →+* F)) (r : E →+* R), (∀ i, Function.Surjective (p i)) → (∀ i x, p i x = 0 → r (e i) * r x = 0) → ∃ κ : F →+* R, ∀ i x, r (e i) * κ (p i x) = r (e i) * r x := by sorry
