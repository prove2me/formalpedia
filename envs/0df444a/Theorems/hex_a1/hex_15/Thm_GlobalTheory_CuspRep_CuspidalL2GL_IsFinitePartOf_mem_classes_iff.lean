-- Prove2me | Theorems.hex_a1.hex_15.Thm_GlobalTheory_CuspRep_CuspidalL2GL_IsFinitePartOf_mem_classes_iff
-- name    : GlobalTheory.CuspRep.CuspidalL2GL.IsFinitePartOf.mem_classes_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:30:12.781218+00:00
-- url     : https://prove2.me/theorems/a11591f8-e4d8-532a-811d-9547237f6371
-- title:
--   Is Finite Part Of: mem classes iff
-- statement:
--   The Is Finite Part Of construction uses the mem classes iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/CuspDiscreteDecompositionGL.lean#L60-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/CuspDiscreteDecompositionGL.lean#L60-L62

import Mathlib
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_67.hex_88.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsUnitaryOfCharIff
import Definitions.hex_57.hex_1e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsNormalisedOfIsDiscrete_4716b443fa233e01
import Definitions.hex_31.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsCompactOperatorOfIsHilbertSchmidt
import Definitions.hex_fd.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHasCentChar
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
  {μ : Measure (GA E a)} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
open GlobalTheory.CuspRep.CuspidalL2GL.IsFinitePartOf
variable {π : CuspSub E a} {H : Submodule ℂ (L2 (latticeGL E a) μ)}

theorem GlobalTheory.CuspRep.CuspidalL2GL.IsFinitePartOf.mem_classes_iff (h : IsFinitePartOf μ π H) {F : L2 (latticeGL E a) μ} :
    F ∈ classes π.V μ ↔ F ∈ H ∧ IsKFinL2 μ F := by sorry
