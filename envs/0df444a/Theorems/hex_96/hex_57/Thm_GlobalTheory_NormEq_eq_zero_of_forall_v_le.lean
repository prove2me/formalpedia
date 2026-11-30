-- Prove2me | Theorems.hex_96.hex_57.Thm_GlobalTheory_NormEq_eq_zero_of_forall_v_le
-- name    : GlobalTheory.NormEq.eq_zero_of_forall_v_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T18:35:16.497028+00:00
-- url     : https://prove2.me/theorems/96571ff5-6054-40ae-8633-3802ce7961f8
-- title:
--   Norm Eq: eq zero of forall v le
-- statement:
--   The Norm Eq construction uses the eq zero of forall v le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfMemAllPowers.lean#L14-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfMemAllPowers.lean#L14-L25

import Mathlib
import Definitions.hex_44.hex_d5.Def_Formalism_SatakeDualWeyl_StatementF
import Definitions.hex_2f.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AevalRootEqZeroIff
import Definitions.hex_2f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitOneAddPiOMul
import Definitions.hex_03.hex_c1.Def_GroundTheory_LocalFields_FilteredSurj
import Definitions.hex_5c.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemAllPowers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix Formalism.UG
noncomputable section
open GlobalTheory GlobalTheory.NormEq
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

theorem GlobalTheory.NormEq.eq_zero_of_forall_v_le {c : L}
    (hc : ∀ m : ℕ, Valued.v c ≤ ((Multiplicative.ofAdd (-(m : ℤ)) : Multiplicative ℤ) : WithZero (Multiplicative ℤ))) :
    c = 0 := by sorry
