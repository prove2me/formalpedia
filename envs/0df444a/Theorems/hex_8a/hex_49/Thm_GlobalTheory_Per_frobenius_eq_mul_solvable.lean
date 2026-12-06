-- Prove2me | Theorems.hex_8a.hex_49.Thm_GlobalTheory_Per_frobenius_eq_mul_solvable
-- name    : GlobalTheory.Per.frobenius_eq_mul_solvable
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T23:11:32.225605+00:00
-- url     : https://prove2.me/theorems/8a4918aa-119d-5093-8d04-c2e8e14d4513
-- title:
--   Per: frobenius eq mul solvable
-- statement:
--   The Per construction uses the frobenius eq mul solvable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAinfUnitFrobeniusEqMul.lean#L131-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAinfUnitFrobeniusEqMul.lean#L131-L136

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Definitions.hex_fc.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TensorRight
import Definitions.hex_54.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAinfUnitFrobeniusEqMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open GlobalTheory GlobalTheory.Per
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc

theorem GlobalTheory.Per.frobenius_eq_mul_solvable :
    ∀ (l : ℕ) [Fact l.Prime] (ω : (Ainf l)ˣ), ∃ η : (Ainf l)ˣ, WittVector.frobenius (η : Ainf l) = ω * η := by sorry
