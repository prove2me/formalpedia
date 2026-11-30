-- Prove2me | Theorems.hex_c7.hex_37.Thm_GlobalTheory_UnfoldingCompare_norm_coords
-- name    : GlobalTheory.UnfoldingCompare.norm_coords
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:18:40.491772+00:00
-- url     : https://prove2.me/theorems/c7374850-6db4-5fdf-899f-85b3aa0f2cdb
-- title:
--   Unfolding Compare: norm coords
-- statement:
--   The Unfolding Compare construction uses the norm coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/FundamentalDomainNeZero.lean#L189-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/FundamentalDomainNeZero.lean#L189-L201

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

theorem GlobalTheory.UnfoldingCompare.norm_coords {E : Type} [Field E] [NumberField E] [StarRing E] (W : HSpace E) (τ : E →+* ℂ)
    (hτ : ∀ a, τ (star a) = star (τ a)) {P Q : ℕ} (A : Matrix (Fin P ⊕ Fin Q) (Fin W.rank) ℂ)
    (hA : Aᴴ * Formalism.UG.Jpq P Q * A = W.gram.map τ) (x : W.V) :
    star (A *ᵥ fun i => τ (W.frame.repr x i)) ⬝ᵥ Formalism.UG.Jpq P Q *ᵥ (A *ᵥ fun i => τ (W.frame.repr x i)) =
      τ (W.hT x x) := by sorry
