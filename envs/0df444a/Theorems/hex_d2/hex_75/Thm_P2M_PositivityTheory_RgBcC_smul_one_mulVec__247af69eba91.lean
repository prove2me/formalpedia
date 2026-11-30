-- Prove2me | Theorems.hex_d2.hex_75.Thm_P2M_PositivityTheory_RgBcC_smul_one_mulVec__247af69eba91
-- name    : P2M_PositivityTheory_RgBcC_smul_one_mulVec__247af69eba91
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:38:28.502129+00:00
-- url     : https://prove2.me/theorems/d275138a-063f-5c3e-a4c6-8f32c1abe4a6
-- title:
--   P2 M Positivity Theory Rg Bc C smul one mul Vec  247af69eba91: P2 M Positivity Theory Rg Bc C smul one mul Vec  247af69eba91
-- statement:
--   The P2 M Positivity Theory Rg Bc C smul one mul Vec  247af69eba91 construction uses the P2 M Positivity Theory Rg Bc C smul one mul Vec  247af69eba91 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/SymZeroCommFrameMatrix.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/SymZeroCommFrameMatrix.lean#L28-L30

import Definitions.hex_0d.hex_27.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_InvCancelRight
import Definitions.hex_7f.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_SymZeroCommFrameMatrix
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
open scoped Kronecker ContDiff ComplexConjugate
open PositivityTheory PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat hb)
variable {n : ℕ} {lam : Fin n → ℤ}

theorem P2M_PositivityTheory_RgBcC_smul_one_mulVec__247af69eba91 {ι₁ : Type*} [Fintype ι₁] [DecidableEq ι₁] (s : ℂ) (v : ι₁ → ℂ) :
    (s • (1 : Matrix ι₁ ι₁ ℂ)) *ᵥ v = s • v := by sorry

alias «PositivityTheory».«RgBcC».«smul_one_mulVec'» := P2M_PositivityTheory_RgBcC_smul_one_mulVec__247af69eba91
