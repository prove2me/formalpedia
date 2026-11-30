-- Prove2me | Theorems.hex_4a.hex_dd.Thm_GlobalTheory_UnfoldingCompare_exists_frame_inv
-- name    : GlobalTheory.UnfoldingCompare.exists_frame_inv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:14:37.868804+00:00
-- url     : https://prove2.me/theorems/4add15a9-9458-51ee-9f4a-802fbb1afe07
-- title:
--   Unfolding Compare: exists frame inv
-- statement:
--   The Unfolding Compare construction uses the exists frame inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/FundamentalDomainNeZero.lean#L67-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/FundamentalDomainNeZero.lean#L67-L93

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
variable {P Q P' Q' : ℕ}

theorem GlobalTheory.UnfoldingCompare.exists_frame_inv (hc : P' + Q' + 1 = P + Q) {x : Fin P ⊕ Fin Q → ℂ}
    (hx : star x ⬝ᵥ Formalism.UG.Jpq P Q *ᵥ x ≠ 0) {C : Matrix (Fin P ⊕ Fin Q) (Fin P' ⊕ Fin Q') ℂ}
    (h1 : Cᴴ * Formalism.UG.Jpq P Q * C = Formalism.UG.Jpq P' Q') (h2 : (Cᴴ * Formalism.UG.Jpq P Q) *ᵥ x = 0) :
    ∃ (N : Matrix ((Fin P' ⊕ Fin Q') ⊕ Unit) (Fin P ⊕ Fin Q) ℂ) (B : Matrix Unit Unit ℂ),
      N * fromCols C (replicateCol Unit x) = 1 ∧ fromCols C (replicateCol Unit x) * N = 1 ∧
      (fromCols C (replicateCol Unit x))ᴴ * Formalism.UG.Jpq P Q * fromCols C (replicateCol Unit x) =
        fromBlocks (Formalism.UG.Jpq P' Q') 0 0 B := by sorry
