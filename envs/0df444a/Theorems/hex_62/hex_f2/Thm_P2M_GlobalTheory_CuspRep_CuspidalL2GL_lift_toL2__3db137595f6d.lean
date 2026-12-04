-- Prove2me | Theorems.hex_62.hex_f2.Thm_P2M_GlobalTheory_CuspRep_CuspidalL2GL_lift_toL2__3db137595f6d
-- name    : P2M_GlobalTheory_CuspRep_CuspidalL2GL_lift_toL2__3db137595f6d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:01:19.429423+00:00
-- url     : https://prove2.me/theorems/62f294a1-d611-5826-a6ab-f74cbd85073e
-- title:
--   P2 M Global Theory Cusp Rep Cuspidal L2 GL lift to L2  3db137595f6d: P2 M Global Theory Cusp Rep Cuspidal L2 GL lift to L2  3db137595f6d
-- statement:
--   The P2 M Global Theory Cusp Rep Cuspidal L2 GL lift to L2  3db137595f6d construction uses the P2 M Global Theory Cusp Rep Cuspidal L2 GL lift to L2  3db137595f6d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/T2SpaceAdelicGeneralLinearGroupNumberField.lean#L324-L325
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/T2SpaceAdelicGeneralLinearGroupNumberField.lean#L324-L325

import Mathlib
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_8b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCompactLatticeGL
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_f0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiscreteTopologyRatN
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Topology
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.OpTrace GlobalTheory.IdeleCovolume GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
variable (μ : Measure (GA E a))
variable {μ} {φ : GA E a → ℂ} {V : Submodule ℂ (Sm E a)} {F : L2 (latticeGL E a) μ}
variable [μ.IsHaarMeasure]

theorem P2M_GlobalTheory_CuspRep_CuspidalL2GL_lift_toL2__3db137595f6d (h : ∀ φ ∈ V, MemL2Quotient (latticeGL E a) μ φ.1) (φ : V) :
    lift (latticeGL E a) (toL2ₗ μ V h φ) =ᵐ[μ] φ.1.1 := by sorry

alias «GlobalTheory».«CuspRep».«CuspidalL2GL».«lift_toL2ₗ» := P2M_GlobalTheory_CuspRep_CuspidalL2GL_lift_toL2__3db137595f6d
