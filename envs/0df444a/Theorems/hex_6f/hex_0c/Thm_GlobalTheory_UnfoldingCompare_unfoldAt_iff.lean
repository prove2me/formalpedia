-- Prove2me | Theorems.hex_6f.hex_0c.Thm_GlobalTheory_UnfoldingCompare_unfoldAt_iff
-- name    : GlobalTheory.UnfoldingCompare.unfoldAt_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:12:09.777157+00:00
-- url     : https://prove2.me/theorems/6f0c4ec7-7c70-5b27-82ed-7238375bb37a
-- title:
--   Unfolding Compare: unfold At iff
-- statement:
--   The Unfolding Compare construction uses the unfold At iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/FundamentalDomainNeZero.lean#L217-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/FundamentalDomainNeZero.lean#L217-L278

import Mathlib
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_34.hex_21.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeTensorUnfolding
import Definitions.hex_b2.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InfiniteCoordinateUnfold
import Definitions.hex_7a.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FundamentalDomainNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnfoldingCompare
open NumberField MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
open scoped ENNReal TensorProduct

theorem GlobalTheory.UnfoldingCompare.unfoldAt_iff (D : D7) : letI := D.host.cmStar
    ∀ (W W' : HSpace D.host.E) (P Q P' Q' : ℕ) (s : Bool) (x : W.V), P' + Q' + 1 = P + Q →
      W.hT x x = (if s then 1 else -1) →
      (IndefiniteRowSideFullHecke.InfiniteCoordinateUnfold.UnfoldAt D W W' P Q P' Q' (if s then 1 else -1) x ↔
        IndefiniteRowSideFullHecke.LatticeTensorUnfolding.UnfoldAt D W W' P Q P' Q' s x) := by sorry
