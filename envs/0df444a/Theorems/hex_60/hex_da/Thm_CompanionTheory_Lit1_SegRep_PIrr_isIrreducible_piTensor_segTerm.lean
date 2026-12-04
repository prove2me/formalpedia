-- Prove2me | Theorems.hex_60.hex_da.Thm_CompanionTheory_Lit1_SegRep_PIrr_isIrreducible_piTensor_segTerm
-- name    : CompanionTheory.Lit1.SegRep.PIrr.isIrreducible_piTensor_segTerm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T19:13:49.290535+00:00
-- url     : https://prove2.me/theorems/60daeaa1-a294-5c56-81b6-0baf72e47e6c
-- title:
--   PIrr: is Irreducible pi Tensor seg Term
-- statement:
--   The PIrr construction uses the is Irreducible pi Tensor seg Term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/SegmentRepresentations/IrreducibleSegments/IsIrreduciblePiTensorSegTerm.lean#L11-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/SegmentRepresentations/IrreducibleSegments/IsIrreduciblePiTensorSegTerm.lean#L11-L19

import Mathlib
import Definitions.hex_ab.hex_b6.Def_CompanionTheory_AutomorphicTheory_SegmentRepresentations_IrreducibleSegments_SegmentRepresentationLit
import Definitions.hex_ff.hex_fd.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_JacquetMultiplicityPosOfSocle
import Definitions.hex_02.hex_35.Def_CompanionTheory_AutomorphicTheory_SegmentRepresentations_IrreducibleSegments_IsIrreduciblePiTensorSegTerm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.JHMult GlobalTheory.Published
open CompanionTheory CompanionTheory.Lit1 CompanionTheory.Lit1.SegRep CompanionTheory.Lit1.SegRep.PIrr

theorem CompanionTheory.Lit1.SegRep.PIrr.isIrreducible_piTensor_segTerm {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] {d : ℕ} (σ : IrrRep (GL (Fin d) k)) (l : ℕ) :
    (piTensor (segTerm σ.ρ l)).IsIrreducible := by sorry
