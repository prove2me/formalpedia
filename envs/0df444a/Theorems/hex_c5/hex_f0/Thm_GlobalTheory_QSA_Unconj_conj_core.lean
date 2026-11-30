-- Prove2me | Theorems.hex_c5.hex_f0.Thm_GlobalTheory_QSA_Unconj_conj_core
-- name    : GlobalTheory.QSA.Unconj.conj_core
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:34:20.512559+00:00
-- url     : https://prove2.me/theorems/c5f06185-6e5a-5903-b896-ac0cfcf5a504
-- title:
--   Unconj: conj core
-- statement:
--   The Unconj construction uses the conj core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemClosureRationalNormOneOfIdempotentConj.lean#L126-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemClosureRationalNormOneOfIdempotentConj.lean#L126-L131

import Mathlib
import Definitions.hex_a3.hex_60.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneMemH0WeightZero
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_64.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureNormOneProductsSubgroupPropertiesStatement
import Definitions.hex_cd.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtInvS
import Definitions.hex_9e.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLocAdele
import Definitions.hex_2e.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemClosureRationalNormOneOfIdempotentConj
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
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.QSA GlobalTheory.QSA.Unconj

theorem GlobalTheory.QSA.Unconj.conj_core {R : Type*} [CommRing R] {a b : R} (η s : R) (hηη : η * η = η) (X c c' h : ℍ[R, a, b])
    (hh : η • h = h) :
    (η • X) * c * h * (c' * ((η * s) • star (η • X))) = X * (c * h * c') * (s • star X) := by sorry
