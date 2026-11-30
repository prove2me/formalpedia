-- Prove2me | Theorems.hex_71.hex_e0.Thm_PositivityTheory_RgBcC_Cxe_swap_rhoW
-- name    : PositivityTheory.RgBcC.Cxe.swap_rhoW
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:35:10.386726+00:00
-- url     : https://prove2.me/theorems/71e01d36-51d7-438d-8105-283012ee52fe
-- title:
--   Cxe: swap rho W
-- statement:
--   The Cxe construction uses the swap rho W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/HaarGramPositivity/ContDiffConjTranspose.lean#L157-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/HaarGramPositivity/ContDiffConjTranspose.lean#L157-L163

import Definitions.hex_72.hex_36.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_HaarGramPositivity_ContDiffOnMatrixIff
import Definitions.hex_1c.hex_2b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_HaarGramPositivity_ContDiffConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff Kronecker
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.Cxe
open PositivityTheory.RgTw (Mat hb)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option linter.unusedSectionVars false
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {n : ℕ}

theorem PositivityTheory.RgBcC.Cxe.swap_rhoW (hR : RmLaws) (lam : Fin n → ℤ) {x : Mat n} (hx : IsUnit x.det) :
    swapJ lam * rhoW lam (xᴴ)⁻¹ = rhoW lam x * swapJ lam := by sorry
