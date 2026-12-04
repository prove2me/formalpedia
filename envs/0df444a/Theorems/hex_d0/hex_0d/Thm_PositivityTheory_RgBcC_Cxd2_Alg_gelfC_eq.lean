-- Prove2me | Theorems.hex_d0.hex_0d.Thm_PositivityTheory_RgBcC_Cxd2_Alg_gelfC_eq
-- name    : PositivityTheory.RgBcC.Cxd2.Alg.gelfC_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:35:38.297656+00:00
-- url     : https://prove2.me/theorems/d00d5850-9e97-5970-88f1-c363db06cf0a
-- title:
--   Alg: gelf C eq
-- statement:
--   The Alg construction uses the gelf C eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/InverseLineDerivatives/TraceModelAlgebra/TraceOnModel.lean#L149-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/InverseLineDerivatives/TraceModelAlgebra/TraceOnModel.lean#L149-L157

import Definitions.hex_94.hex_67.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GelfA
import Definitions.hex_00.hex_7f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_IsMultZero

namespace PositivityTheory.RgBcC.Cxd2.Alg
end PositivityTheory.RgBcC.Cxd2.Alg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MvPolynomial
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.Cxd2 PositivityTheory.RgBcC.Cxd2.Alg
open GlobalTheory.Mem.Gelf (rowE GlRel gelfC)
variable {n : ℕ}

theorem PositivityTheory.RgBcC.Cxd2.Alg.gelfC_eq (lam : Fin n → ℤ) (k : ℕ) :
    gelfC (fun a => (lam a : ℂ)) k = GlobalTheory.Dec.gelfVal (infOf lam true) k := by sorry
