-- Prove2me | Theorems.hex_59.hex_16.Thm_GlobalTheory_PlaneNormApprox_continuous_gram2R
-- name    : GlobalTheory.PlaneNormApprox.continuous_gram2R
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:26:22.079683+00:00
-- url     : https://prove2.me/theorems/59160043-f7ce-523e-b8dc-bd6e4073ad04
-- title:
--   Plane Norm Approx: continuous gram2 R
-- statement:
--   The Plane Norm Approx construction uses the continuous gram2 R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitNormGramDetRationalApproximation.lean#L108-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitNormGramDetRationalApproximation.lean#L108-L113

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
variable [NumberField F] [NumberField E] (K : Type) [NontriviallyNormedField K] [CompleteSpace K] [Algebra F K]
variable [IsModuleTopology K (K ⊗[F] E)] [IsTopologicalRing (K ⊗[F] E)]

theorem GlobalTheory.PlaneNormApprox.continuous_gram2R {X : Type} [TopologicalSpace X] (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
    {f g : X → Fin M → K ⊗[F] E} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun t => gram2R K σ J (f t) (g t) := by sorry
