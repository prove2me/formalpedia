-- Prove2me | Theorems.hex_8c.hex_da.Thm_P2M_GlobalTheory_QSA_FujisakiQ_continuous_const_mul__7d3e7f1b9b7e
-- name    : P2M_GlobalTheory_QSA_FujisakiQ_continuous_const_mul__7d3e7f1b9b7e
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:16:01.253069+00:00
-- url     : https://prove2.me/theorems/8cda8730-a4f2-58eb-9d84-3b849ac920e7
-- title:
--   P2 M Global Theory QSA Fujisaki Q continuous const mul  7d3e7f1b9b7e: P2 M Global Theory QSA Fujisaki Q continuous const mul  7d3e7f1b9b7e
-- statement:
--   The P2 M Global Theory QSA Fujisaki Q continuous const mul  7d3e7f1b9b7e construction uses the P2 M Global Theory QSA Fujisaki Q continuous const mul  7d3e7f1b9b7e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FujisakiDivisionQuaternionAlgebraModCentre.lean#L88-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FujisakiDivisionQuaternionAlgebraModCentre.lean#L88-L90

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
variable [TopologicalSpace R] [IsTopologicalRing R]

theorem P2M_GlobalTheory_QSA_FujisakiQ_continuous_const_mul__7d3e7f1b9b7e (c : ℍ[R, a, b]) : Continuous fun u : ℍ[R, a, b] => c * u := by sorry

alias «GlobalTheory».«QSA».«FujisakiQ».«continuous_const_mul'» := P2M_GlobalTheory_QSA_FujisakiQ_continuous_const_mul__7d3e7f1b9b7e
