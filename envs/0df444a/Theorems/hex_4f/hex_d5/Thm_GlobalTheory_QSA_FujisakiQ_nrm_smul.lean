-- Prove2me | Theorems.hex_4f.hex_d5.Thm_GlobalTheory_QSA_FujisakiQ_nrm_smul
-- name    : GlobalTheory.QSA.FujisakiQ.nrm_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:26:01.011567+00:00
-- url     : https://prove2.me/theorems/4fd5b231-49d7-5aa7-ad21-39e48493e1a8
-- title:
--   Fujisaki Q: nrm smul
-- statement:
--   The Fujisaki Q construction uses the nrm smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FujisakiDivisionQuaternionAlgebraModCentre.lean#L44-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FujisakiDivisionQuaternionAlgebraModCentre.lean#L44-L45

import Mathlib
import Definitions.hex_a3.hex_60.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneMemH0WeightZero
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_d3.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicMinkowskiExistsShortRationalVectorStatement
import Definitions.hex_91.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FujisakiDivisionQuaternionAlgebraModCentre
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
open GlobalTheory GlobalTheory.QSA GlobalTheory.QSA.FujisakiQ
variable {R : Type*} [CommRing R] {a b : R}

theorem GlobalTheory.QSA.FujisakiQ.nrm_smul (t : R) (x : ℍ[R, a, b]) : nrm (t • x) = t ^ 2 * nrm x := by sorry
