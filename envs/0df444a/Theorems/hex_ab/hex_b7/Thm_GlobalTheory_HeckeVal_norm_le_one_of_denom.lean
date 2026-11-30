-- Prove2me | Theorems.hex_ab.hex_b7.Thm_GlobalTheory_HeckeVal_norm_le_one_of_denom
-- name    : GlobalTheory.HeckeVal.norm_le_one_of_denom
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:44:46.935441+00:00
-- url     : https://prove2.me/theorems/abb73ad6-4ca1-579d-8403-7999e2617d59
-- title:
--   Hecke Val: norm le one of denom
-- statement:
--   The Hecke Val construction uses the norm le one of denom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnitaryHeckeCharacterValues.lean#L186-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnitaryHeckeCharacterValues.lean#L186-L189

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_6d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryHeckeCharacterValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.HeckeVal

theorem GlobalTheory.HeckeVal.norm_le_one_of_denom {E : Type} [Field E] {p : ℕ} [Fact p.Prime] (ψ : E →+* ℂ_[p]) {M : ℕ}
    (hM : M.Coprime p) {b : E} (hb : IsIntegral ℤ ((M : E) * b)) : ‖ψ b‖ ≤ 1 := by sorry
