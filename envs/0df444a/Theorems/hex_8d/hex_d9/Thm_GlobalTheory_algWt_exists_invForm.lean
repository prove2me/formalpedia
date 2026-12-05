-- Prove2me | Theorems.hex_8d.hex_d9.Thm_GlobalTheory_algWt_exists_invForm
-- name    : GlobalTheory.algWt_exists_invForm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:49:22.670506+00:00
-- url     : https://prove2.me/theorems/8dd90dc3-92aa-5b6b-a7f7-c4bd3d23c7fb
-- title:
--   Global Theory: alg Wt exists inv Form
-- statement:
--   The Global Theory construction uses the alg Wt exists inv Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AlgWtExistsInvForm.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AlgWtExistsInvForm.lean#L8-L11

import Mathlib
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_90.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantHermitianWeightFormStatement
import Definitions.hex_f7.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgWtExistsInvForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory

theorem GlobalTheory.algWt_exists_invForm : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ)
    (a : Formalism.L2.NG.AlgWt L n), ∃ β : a.W →ₗ⋆[ℂ] a.W →ₗ[ℂ] ℂ, GlobalTheory.CoefDuty.IsInvForm a β := by sorry
