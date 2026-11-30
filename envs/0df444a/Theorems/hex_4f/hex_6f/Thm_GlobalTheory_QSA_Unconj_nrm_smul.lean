-- Prove2me | Theorems.hex_4f.hex_6f.Thm_GlobalTheory_QSA_Unconj_nrm_smul
-- name    : GlobalTheory.QSA.Unconj.nrm_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:34:21.015185+00:00
-- url     : https://prove2.me/theorems/4f6f500b-0178-5bee-a494-6328573c1c1a
-- title:
--   Unconj: nrm smul
-- statement:
--   The Unconj construction uses the nrm smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemClosureRationalNormOneOfIdempotentConj.lean#L115-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemClosureRationalNormOneOfIdempotentConj.lean#L115-L118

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
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.QSA.Unconj.nrm_smul {R : Type*} [CommRing R] {a b : R} (s : R) (x : ℍ[R, a, b]) : nrm (s • x) = s ^ 2 * nrm x := by sorry
