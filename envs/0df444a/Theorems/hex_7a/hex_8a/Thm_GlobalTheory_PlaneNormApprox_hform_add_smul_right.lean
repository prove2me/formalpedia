-- Prove2me | Theorems.hex_7a.hex_8a.Thm_GlobalTheory_PlaneNormApprox_hform_add_smul_right
-- name    : GlobalTheory.PlaneNormApprox.hform_add_smul_right
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:16:27.390123+00:00
-- url     : https://prove2.me/theorems/7a8ae036-8816-5da0-b142-4f2aff8d42c5
-- title:
--   Plane Norm Approx: hform add smul right
-- statement:
--   The Plane Norm Approx construction uses the hform add smul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitNormGramDetRationalApproximation.lean#L201-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitNormGramDetRationalApproximation.lean#L201-L205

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
variable {A : Type} [CommRing A] {M : ℕ}

theorem GlobalTheory.PlaneNormApprox.hform_add_smul_right (s : A →+* A) (J : Matrix (Fin M) (Fin M) A) (a b d : Fin M → A) (c : A) :
    Formalism.UG.hform s J a (b + c • d) = Formalism.UG.hform s J a b + c * Formalism.UG.hform s J a d := by sorry
