-- Prove2me | Theorems.hex_cf.hex_f9.Thm_GlobalTheory_T_rayClassField_degree_le_and_rootDiscrBound
-- name    : GlobalTheory.T.rayClassField_degree_le_and_rootDiscrBound
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:25:29.550061+00:00
-- url     : https://prove2.me/theorems/cff92fc9-2f31-5d13-a435-30dcffb411ab
-- title:
--   T: ray Class Field degree le and root Discr Bound
-- statement:
--   The T construction uses the ray Class Field degree le and root Discr Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RayClassFieldDegreeLeAndRootDiscrBoundStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RayClassFieldDegreeLeAndRootDiscrBoundStatement.lean#L9-L10

import Mathlib
import Definitions.hex_7e.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayClassFieldDegreeLeAndRootDiscrBound
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_80.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_JointQ
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_1e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayClassFieldDegreeLeAndRootDiscrBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Mem GlobalTheory.Mem.Fld GlobalTheory.FieldSize
open scoped IntermediateField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.rayClassField_degree_le_and_rootDiscrBound : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (φ : E →+* ℂ) (N : ℕ) (M : IntermediateField ℚ ℂ) (h : IsRayFieldIn φ (natIdeal E N) M), N ≠ 0 → degOver φ M h.emb_mem ≤ classNumber E * N ^ Module.finrank ℚ E ∧ Sz M (Real.log (Module.finrank ℚ E) + Real.log (degOver φ M h.emb_mem)) (Real.log |((discr E : ℤ) : ℝ)| / Module.finrank ℚ E + Real.log N + Real.log (degOver φ M h.emb_mem)) := by sorry
