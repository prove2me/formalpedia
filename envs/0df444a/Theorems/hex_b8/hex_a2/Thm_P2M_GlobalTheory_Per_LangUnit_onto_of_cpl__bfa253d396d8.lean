-- Prove2me | Theorems.hex_b8.hex_a2.Thm_P2M_GlobalTheory_Per_LangUnit_onto_of_cpl__bfa253d396d8
-- name    : P2M_GlobalTheory_Per_LangUnit_onto_of_cpl__bfa253d396d8
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T23:15:25.716863+00:00
-- url     : https://prove2.me/theorems/b8a2d656-98cd-5f42-9bcc-03191939c7cf
-- title:
--   P2 M Global Theory Per Lang Unit onto of cpl  bfa253d396d8: P2 M Global Theory Per Lang Unit onto of cpl  bfa253d396d8
-- statement:
--   The P2 M Global Theory Per Lang Unit onto of cpl  bfa253d396d8 construction uses the P2 M Global Theory Per Lang Unit onto of cpl  bfa253d396d8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAinfUnitFrobeniusEqMul.lean#L15-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAinfUnitFrobeniusEqMul.lean#L15-L34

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
open GlobalTheory GlobalTheory.Per GlobalTheory.Per.LangUnit
open GlobalTheory.Cyc.FontW

theorem P2M_GlobalTheory_Per_LangUnit_onto_of_cpl__bfa253d396d8 {l : ℕ} {M : Type} [AddCommGroup M] (hM : Cpl l M) (f : M →+ M)
    (h : ∀ y, ∃ x z, f x - y = l • z) : Function.Surjective f := by sorry

alias «GlobalTheory».«Per».«LangUnit».«onto_of_cpl'» := P2M_GlobalTheory_Per_LangUnit_onto_of_cpl__bfa253d396d8
