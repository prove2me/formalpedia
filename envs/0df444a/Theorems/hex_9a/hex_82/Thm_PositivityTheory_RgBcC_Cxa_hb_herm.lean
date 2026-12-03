-- Prove2me | Theorems.hex_9a.hex_82.Thm_PositivityTheory_RgBcC_Cxa_hb_herm
-- name    : PositivityTheory.RgBcC.Cxa.hb_herm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T07:06:06.406825+00:00
-- url     : https://prove2.me/theorems/9a82a48c-3e4e-5c85-b1b8-87c1250a9433
-- title:
--   Cxa: hb herm
-- statement:
--   The Cxa construction uses the hb herm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/ConjugateTransposeDerivatives/TraceSingleMulSingle.lean#L24-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/ConjugateTransposeDerivatives/TraceSingleMulSingle.lean#L24-L31

import Definitions.hex_50.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_SwapLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
namespace PositivityTheory.RgBcC.Cxa
end PositivityTheory.RgBcC.Cxa
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexConjugate
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.Cxa
open PositivityTheory.RgTw (Mat hb)
variable {n : ℕ}

theorem PositivityTheory.RgBcC.Cxa.hb_herm (p : Fin n × Fin n) : (hb p).IsHermitian := by sorry
