-- Prove2me | Theorems.hex_93.hex_1c.Thm_P2M_PositivityTheory_RgBcC_neg_kron__34926f643573
-- name    : P2M_PositivityTheory_RgBcC_neg_kron__34926f643573
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:37:17.42405+00:00
-- url     : https://prove2.me/theorems/931cad48-2f3f-5761-9b33-27b99e3f0eb4
-- title:
--   P2 M Positivity Theory Rg Bc C neg kron  34926f643573: P2 M Positivity Theory Rg Bc C neg kron  34926f643573
-- statement:
--   The P2 M Positivity Theory Rg Bc C neg kron  34926f643573 construction uses the P2 M Positivity Theory Rg Bc C neg kron  34926f643573 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/SymZeroCommFrameMatrix.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/SymZeroCommFrameMatrix.lean#L25-L26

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

theorem P2M_PositivityTheory_RgBcC_neg_kron__34926f643573 {ι₁ ι₂ : Type*} (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₂ ι₂ ℂ) : (-A) ⊗ₖ B = -(A ⊗ₖ B) := by sorry

alias «PositivityTheory».«RgBcC».«neg_kron'» := P2M_PositivityTheory_RgBcC_neg_kron__34926f643573
