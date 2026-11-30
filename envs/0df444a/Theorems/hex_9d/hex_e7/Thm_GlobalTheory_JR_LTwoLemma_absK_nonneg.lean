-- Prove2me | Theorems.hex_9d.hex_e7.Thm_GlobalTheory_JR_LTwoLemma_absK_nonneg
-- name    : GlobalTheory.JR.LTwoLemma.absK_nonneg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T17:34:28.85242+00:00
-- url     : https://prove2.me/theorems/9de719c4-411c-4931-b580-79c3d1283f65
-- title:
--   LTwo Lemma: abs K nonneg
-- statement:
--   The LTwo Lemma construction uses the abs K nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/KirillovVanishingOfLimit.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/KirillovVanishingOfLimit.lean#L31-L32

import Mathlib
import Definitions.hex_5f.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTestRep
import Definitions.hex_5d.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerBoundBigCellStatement
import Definitions.hex_89.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnimodularHeightSqLintegralLtTopStatement
import Definitions.hex_cb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfTruncatedFourierTendstoZeroEtaleStatement
import Definitions.hex_5a.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerFunctionalWeylVanishOfWeylUnipotentZeroStatement
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KirillovVanishingOfLimit
import Theorems.hex_a6.hex_0c.Thm_GlobalTheory_JR_LamBound_absK_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.JR GlobalTheory.JR.LTwoLemma
variable {F E : Type} [NontriviallyNormedField F] [NontriviallyNormedField E] [NormedAlgebra F E] [StarRing E]

theorem GlobalTheory.JR.LTwoLemma.absK_nonneg (A : Et F E) (t : A.K) : 0 ≤ A.absK t := by sorry
