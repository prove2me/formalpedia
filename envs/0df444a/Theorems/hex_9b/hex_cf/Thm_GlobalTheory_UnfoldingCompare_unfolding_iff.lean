-- Prove2me | Theorems.hex_9b.hex_cf.Thm_GlobalTheory_UnfoldingCompare_unfolding_iff
-- name    : GlobalTheory.UnfoldingCompare.unfolding_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:12:17.972176+00:00
-- url     : https://prove2.me/theorems/9bcfdd20-0d8d-5218-bf33-ecb28ef4e98d
-- title:
--   Unfolding Compare: unfolding iff
-- statement:
--   The Unfolding Compare construction uses the unfolding iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/FundamentalDomainNeZero.lean#L312-L314
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/FundamentalDomainNeZero.lean#L312-L314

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

theorem GlobalTheory.UnfoldingCompare.unfolding_iff (D : D7) : IndefiniteRowSideFullHecke.InfiniteCoordinateUnfold.Unfolding D ↔ IndefiniteRowSideFullHecke.LatticeTensorUnfolding.Unfolding D := by sorry
