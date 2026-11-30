-- Prove2me | Theorems.hex_d5.hex_a2.Thm_GlobalTheory_HomConjDet_homMat_injective
-- name    : GlobalTheory.HomConjDet.homMat_injective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:01:45.556703+00:00
-- url     : https://prove2.me/theorems/d5a2f829-db35-56e7-adfa-6cffbbae3cdd
-- title:
--   Hom Conj Det: hom Mat injective
-- statement:
--   The Hom Conj Det construction uses the hom Mat injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DetConjOnMatricesKillingIntoSubspace.lean#L60-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DetConjOnMatricesKillingIntoSubspace.lean#L60-L65

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_73.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviMaxCompactClosedSubgroups
import Definitions.hex_8e.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetConjOnMatricesKillingIntoSubspace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.HomConjDet
variable {n : ℕ}

theorem GlobalTheory.HomConjDet.homMat_injective (P Q : Submodule ℂ (Fin n → ℂ)) : Function.Injective (homMat P Q) := by sorry
