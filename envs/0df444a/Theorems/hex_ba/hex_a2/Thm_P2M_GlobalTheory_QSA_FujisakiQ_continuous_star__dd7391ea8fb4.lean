-- Prove2me | Theorems.hex_ba.hex_a2.Thm_P2M_GlobalTheory_QSA_FujisakiQ_continuous_star__dd7391ea8fb4
-- name    : P2M_GlobalTheory_QSA_FujisakiQ_continuous_star__dd7391ea8fb4
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:15:10.605975+00:00
-- url     : https://prove2.me/theorems/baa225bc-96d6-5135-9a70-6727d2ae7211
-- title:
--   P2 M Global Theory QSA Fujisaki Q continuous star  dd7391ea8fb4: P2 M Global Theory QSA Fujisaki Q continuous star  dd7391ea8fb4
-- statement:
--   The P2 M Global Theory QSA Fujisaki Q continuous star  dd7391ea8fb4 construction uses the P2 M Global Theory QSA Fujisaki Q continuous star  dd7391ea8fb4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FujisakiDivisionQuaternionAlgebraModCentre.lean#L76-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FujisakiDivisionQuaternionAlgebraModCentre.lean#L76-L78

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

theorem P2M_GlobalTheory_QSA_FujisakiQ_continuous_star__dd7391ea8fb4 : Continuous (star : ℍ[R, a, b] → ℍ[R, a, b]) := by sorry

alias «GlobalTheory».«QSA».«FujisakiQ».«continuous_star'» := P2M_GlobalTheory_QSA_FujisakiQ_continuous_star__dd7391ea8fb4
