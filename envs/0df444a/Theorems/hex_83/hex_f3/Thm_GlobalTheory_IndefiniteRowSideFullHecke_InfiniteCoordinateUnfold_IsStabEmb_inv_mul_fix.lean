-- Prove2me | Theorems.hex_83.hex_f3.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InfiniteCoordinateUnfold_IsStabEmb_inv_mul_fix
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.InfiniteCoordinateUnfold.IsStabEmb.inv_mul_fix
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:06:21.809002+00:00
-- url     : https://prove2.me/theorems/83f36035-2f97-5920-9649-891e71d1846f
-- title:
--   Is Stab Emb: inv mul fix
-- statement:
--   The Is Stab Emb construction uses the inv mul fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/InfiniteCoordinateUnfold.lean#L100-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/InfiniteCoordinateUnfold.lean#L100-L107

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_b2.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InfiniteCoordinateUnfold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.InfiniteCoordinateUnfold
open NumberField MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
open scoped ENNReal TensorProduct

theorem GlobalTheory.IndefiniteRowSideFullHecke.InfiniteCoordinateUnfold.IsStabEmb.inv_mul_fix {P' Q' P Q : ℕ} {x₀ : Fin P ⊕ Fin Q → ℂ} {j : UpqT P' Q' →* UpqT P Q}
    (hj : IsStabEmb x₀ j) (g' : UpqT P' Q') (g : UpqT P Q) :
    UpqT.mat (j g' * g)⁻¹ *ᵥ x₀ = UpqT.mat g⁻¹ *ᵥ x₀ := by sorry
