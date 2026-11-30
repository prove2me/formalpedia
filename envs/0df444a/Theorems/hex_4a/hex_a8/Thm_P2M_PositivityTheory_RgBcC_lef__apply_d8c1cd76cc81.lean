-- Prove2me | Theorems.hex_4a.hex_a8.Thm_P2M_PositivityTheory_RgBcC_lef__apply_d8c1cd76cc81
-- name    : P2M_PositivityTheory_RgBcC_lef__apply_d8c1cd76cc81
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:35:32.244563+00:00
-- url     : https://prove2.me/theorems/4aa8262d-d4f7-5ddd-8633-dbcdb0c546c3
-- title:
--   P2 M Positivity Theory Rg Bc C lef  apply d8c1cd76cc81: P2 M Positivity Theory Rg Bc C lef  apply d8c1cd76cc81
-- statement:
--   The P2 M Positivity Theory Rg Bc C lef  apply d8c1cd76cc81 construction uses the P2 M Positivity Theory Rg Bc C lef  apply d8c1cd76cc81 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/SymZeroCommFrameMatrix.lean#L14-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/SymZeroCommFrameMatrix.lean#L14-L14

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

theorem P2M_PositivityTheory_RgBcC_lef__apply_d8c1cd76cc81 : lefΓ n lam = cjL lam (gamM (-1 : Matrix (Md n) (Md n) ℂ) ⊗ₖ (1 : Matrix (Jd n lam × Jd n lam) (Jd n lam × Jd n lam) ℂ)) := by sorry

alias «PositivityTheory».«RgBcC».«lefΓ_apply» := P2M_PositivityTheory_RgBcC_lef__apply_d8c1cd76cc81
