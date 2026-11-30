-- Prove2me | Theorems.hex_61.hex_62.Thm_GlobalTheory_TjCount_Tj_complex_ne_zero_iff
-- name    : GlobalTheory.TjCount.Tj_complex_ne_zero_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:08:51.102302+00:00
-- url     : https://prove2.me/theorems/61626dfe-976d-59a7-b976-62d9e4a2fd33
-- title:
--   Tj Count: Tj complex ne zero iff
-- statement:
--   The Tj Count construction uses the Tj complex ne zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeTjCosetsFiniteCardLe.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeTjCosetsFiniteCardLe.lean#L8-L12

import Mathlib
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Definitions.hex_50.hex_3b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Tjcosets
import Definitions.hex_bf.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeTjCosetsFiniteCardLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.TjCount

theorem GlobalTheory.TjCount.Tj_complex_ne_zero_iff {L : Type} [Field L] (n : ℕ) (O : Subring L) (ϖ : L) (j : ℕ)
    (g : GL (Fin n) L) : Formalism.UG.Tj ℂ n O ϖ j g ≠ 0 ↔ Formalism.UG.Tj ℤ n O ϖ j g ≠ 0 := by sorry
