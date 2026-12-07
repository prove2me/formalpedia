-- Prove2me | Theorems.hex_b1.hex_29.Thm_GlobalTheory_T_ringHom_eq_of_isAdicCompletionMap
-- name    : GlobalTheory.T.ringHom_eq_of_isAdicCompletionMap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:09:01.541666+00:00
-- url     : https://prove2.me/theorems/b129b48a-c2bb-5ec6-9dcc-66a5b5e32302
-- title:
--   T: ring Hom eq of is Adic Completion Map
-- statement:
--   The T construction uses the ring Hom eq of is Adic Completion Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RingHomEqOfIsAdicCompletionMapStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RingHomEqOfIsAdicCompletionMapStatement.lean#L8-L9

import Mathlib
import Definitions.hex_8f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingHomEqOfIsAdicCompletionMap
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_36.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingHomEqOfIsAdicCompletionMapStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ringHom_eq_of_isAdicCompletionMap : ∀ (L : Type) [CommRing L] (Q : Type) [CommRing Q] (C : Type) [CommRing C] (i : L →+* Q) (J : Ideal L) (JC : Ideal C), IsCompl i J → IsHausdorff JC C → ∀ (h h' : Q →+* C), J.map (h.comp i) ≤ JC → h.comp i = h'.comp i → h = h' := by sorry
