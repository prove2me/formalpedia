-- Prove2me | Theorems.hex_aa.hex_e4.Thm_GlobalTheory_QSA_nrm_sum_orthIdem_smul
-- name    : GlobalTheory.QSA.nrm_sum_orthIdem_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:25:59.747313+00:00
-- url     : https://prove2.me/theorems/aae4ffd5-ff6d-5442-8cb9-77ea1d9f0679
-- title:
--   QSA: nrm sum orth Idem smul
-- statement:
--   The QSA construction uses the nrm sum orth Idem smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitIntertwinerAdelicQuaternion.lean#L17-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitIntertwinerAdelicQuaternion.lean#L17-L33

import Mathlib
import Definitions.hex_a3.hex_60.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneMemH0WeightZero
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_6f.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrthogonalIdempotentsAdeleUnitCombinationStatement
import Definitions.hex_50.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitIntertwinerAdelicQuaternion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.QSA GlobalTheory.Published
open Matrix
open scoped Quaternion Topology TensorProduct
open GlobalTheory GlobalTheory.QSA

theorem GlobalTheory.QSA.nrm_sum_orthIdem_smul {R : Type*} [CommRing R] {a b : R} {ι : Type} [Fintype ι] (η : ι → R)
    (y : ι → ℍ[R, a, b]) (h1 : ∀ i, η i * η i = η i) (h2 : ∀ i j, i ≠ j → η i * η j = 0)
    (h3 : ∑ i, η i = 1) : nrm (∑ i, η i • y i) = ∑ i, η i * nrm (y i) := by sorry
