-- Prove2me | Theorems.hex_7f.hex_fa.Thm_P2M_GlobalTheory_QSA_DivAssembly_nrm_one__7afcc79d112c
-- name    : P2M_GlobalTheory_QSA_DivAssembly_nrm_one__7afcc79d112c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:57:46.908888+00:00
-- url     : https://prove2.me/theorems/7ffa3d45-38f2-50a0-ad02-271b158fef7a
-- title:
--   P2 M Global Theory QSA Div Assembly nrm one  7afcc79d112c: P2 M Global Theory QSA Div Assembly nrm one  7afcc79d112c
-- statement:
--   The P2 M Global Theory QSA Div Assembly nrm one  7afcc79d112c construction uses the P2 M Global Theory QSA Div Assembly nrm one  7afcc79d112c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StrongApproximationNormOneDivisionQuaternion.lean#L24-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StrongApproximationNormOneDivisionQuaternion.lean#L24-L24

import Mathlib
import Definitions.hex_a3.hex_60.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneMemH0WeightZero
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_9f.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FujisakiDivisionQuaternionAlgebraModCentreStatement
import Definitions.hex_64.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureNormOneProductsSubgroupPropertiesStatement
import Definitions.hex_6d.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInverseConjMemClosureOfIsCompactStatement
import Definitions.hex_57.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormOneQuaternionNearConjRationalTimesSupportedStatement
import Definitions.hex_0f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuaternionAlgebraTopologicalRingStatement
import Definitions.hex_3f.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPlacesIdempotentNearOneAdelesStatement
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemClosureRationalNormOneOfIdempotentConjStatement
import Definitions.hex_37.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrongApproximationNormOneDivisionQuaternion
import Theorems.hex_17.hex_dc.Thm_P2M_GlobalTheory_QSA_Grp_nrm_one__db3fe4727c58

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
open GlobalTheory GlobalTheory.QSA GlobalTheory.QSA.DivAssembly
variable {R : Type*} [CommRing R] {a b : R}

theorem P2M_GlobalTheory_QSA_DivAssembly_nrm_one__7afcc79d112c : nrm (1 : ℍ[R, a, b]) = 1 := by sorry

alias «GlobalTheory».«QSA».«DivAssembly».«nrm_one'» := P2M_GlobalTheory_QSA_DivAssembly_nrm_one__7afcc79d112c
