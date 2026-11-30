-- Prove2me | Theorems.hex_75.hex_74.Thm_GlobalTheory_et_units_near_one_inverse_continuousAt
-- name    : GlobalTheory.et_units_near_one_inverse_continuousAt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T22:18:36.015639+00:00
-- url     : https://prove2.me/theorems/7574108d-a7e8-46f2-a2eb-5b49b9e0eaf2
-- title:
--   Global Theory: et units near one inverse continuous At
-- statement:
--   The Global Theory construction uses the et units near one inverse continuous At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EtaleHermitianPairEventuallyIsUnitContinuousAtIn.lean#L51-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EtaleHermitianPairEventuallyIsUnitContinuousAtIn.lean#L51-L54

import Mathlib
import Definitions.hex_5f.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTestRep
import Definitions.hex_89.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleHermitianPairEventuallyIsUnitContinuousAtIn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
open GlobalTheory

theorem GlobalTheory.et_units_near_one_inverse_continuousAt :
    ∀ (F E : Type) [NontriviallyNormedField F] [NontriviallyNormedField E] [NormedAlgebra F E] [StarRing E]
      (A : Et F E), (∀ᶠ a in 𝓝 (1 : A.K), IsUnit a) ∧ ContinuousAt Ring.inverse (1 : A.K) := by sorry
