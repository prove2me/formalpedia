-- Prove2me | Theorems.hex_83.hex_04.Thm_GlobalTheory_JR_Et_uHom_apply
-- name    : GlobalTheory.JR.Et.uHom_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T17:23:02.177612+00:00
-- url     : https://prove2.me/theorems/83045ad3-cd7d-41e1-a08d-fd6bee63cae6
-- title:
--   Et: u Hom apply
-- statement:
--   The Et construction uses the u Hom apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MulMatMemUnitaryGroup.lean#L69-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MulMatMemUnitaryGroup.lean#L69-L70

import Mathlib
import Definitions.hex_5f.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTestRep
import Definitions.hex_67.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MulMatMemUnitaryGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.JR GlobalTheory.JR.Et
variable {F E : Type} [NontriviallyNormedField F] [NontriviallyNormedField E] [NormedAlgebra F E] [StarRing E]
  (A : Et F E)

theorem GlobalTheory.JR.Et.uHom_apply {r : ℕ} {x : A.K} {j : A.L ≃ₗ[E] (Fin r → E)} (hx : A.IsIsom x j) (t : unitary A.L) :
    (A.uHom hx t : Matrix (Fin r) (Fin r) E) = A.mulMat j t := by sorry
