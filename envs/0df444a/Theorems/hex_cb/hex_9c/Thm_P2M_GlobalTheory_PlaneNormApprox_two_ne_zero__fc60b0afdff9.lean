-- Prove2me | Theorems.hex_cb.hex_9c.Thm_P2M_GlobalTheory_PlaneNormApprox_two_ne_zero__fc60b0afdff9
-- name    : P2M_GlobalTheory_PlaneNormApprox_two_ne_zero__fc60b0afdff9
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:13:02.626995+00:00
-- url     : https://prove2.me/theorems/cb9c1d73-5d56-51bd-9cb8-da96905bcb46
-- title:
--   P2 M Global Theory Plane Norm Approx two ne zero  fc60b0afdff9: P2 M Global Theory Plane Norm Approx two ne zero  fc60b0afdff9
-- statement:
--   The P2 M Global Theory Plane Norm Approx two ne zero  fc60b0afdff9 construction uses the P2 M Global Theory Plane Norm Approx two ne zero  fc60b0afdff9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitNormGramDetRationalApproximation.lean#L78-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitNormGramDetRationalApproximation.lean#L78-L81

import Mathlib
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_e6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitNormOne
import Definitions.hex_24.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianFormFiniteZerosOnLineCmExt
import Definitions.hex_7d.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquaringOpenAtOneOfCompleteTwoNeZero
import Definitions.hex_78.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitNormGramDetRationalApproximation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published GlobalTheory.PlaneNorm Topology
open scoped TensorProduct
open GlobalTheory GlobalTheory.PlaneNormApprox
variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable (K : Type) [Field K] [Algebra F K]

theorem P2M_GlobalTheory_PlaneNormApprox_two_ne_zero__fc60b0afdff9 (F₀ K₀ : Type) [Field F₀] [CharZero F₀] [Field K₀] [Algebra F₀ K₀] : (2 : K₀) ≠ 0 := by sorry

alias «GlobalTheory».«PlaneNormApprox».«two_ne_zero'» := P2M_GlobalTheory_PlaneNormApprox_two_ne_zero__fc60b0afdff9
