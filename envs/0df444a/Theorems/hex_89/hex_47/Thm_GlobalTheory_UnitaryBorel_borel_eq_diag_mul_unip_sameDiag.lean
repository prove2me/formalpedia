-- Prove2me | Theorems.hex_89.hex_47.Thm_GlobalTheory_UnitaryBorel_borel_eq_diag_mul_unip_sameDiag
-- name    : GlobalTheory.UnitaryBorel.borel_eq_diag_mul_unip_sameDiag
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:49:23.849076+00:00
-- url     : https://prove2.me/theorems/8947a886-c5a5-5d15-bcda-af3a6eda9290
-- title:
--   Unitary Borel: borel eq diag mul unip same Diag
-- statement:
--   The Unitary Borel construction uses the borel eq diag mul unip same Diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryBorelEqDiagonalMulUnipotent.lean#L8-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryBorelEqDiagonalMulUnipotent.lean#L8-L26

import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_eb.hex_33.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_FSatakeC
import Definitions.hex_41.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryBorelEqDiagonalMulUnipotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG
open GlobalTheory GlobalTheory.UnitaryBorel

theorem GlobalTheory.UnitaryBorel.borel_eq_diag_mul_unip_sameDiag : ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] (σ : L →+* L) (n : ℕ)
    (β : GU σ n), IsBorelU β →
    ∃ t ν : GU σ n, β = t * ν ∧ IsUnipU ν ∧
      (∀ i j, i ≠ j → ((t : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i j = 0) ∧
      ∀ i, ((t : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i i = ((β : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i i := by sorry
