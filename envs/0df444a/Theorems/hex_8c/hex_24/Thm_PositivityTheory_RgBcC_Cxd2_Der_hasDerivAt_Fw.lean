-- Prove2me | Theorems.hex_8c.hex_24.Thm_PositivityTheory_RgBcC_Cxd2_Der_hasDerivAt_Fw
-- name    : PositivityTheory.RgBcC.Cxd2.Der.hasDerivAt_Fw
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T07:02:01.285316+00:00
-- url     : https://prove2.me/theorems/8c249baf-6a05-511f-be02-e73a9df41899
-- title:
--   Der: has Deriv At Fw
-- statement:
--   The Der construction uses the has Deriv At Fw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/InverseLineDerivatives/DeterminantRankOneUpdate/DetOneAddSingle.lean#L99-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/InverseLineDerivatives/DeterminantRankOneUpdate/DetOneAddSingle.lean#L99-L114

import Definitions.hex_a5.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_InverseLineDerivatives_AtTraceT
import Definitions.hex_6a.hex_4a.Def_P2M_ArchDetOneAddSingle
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
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.Cxd2 PositivityTheory.RgBcC.Cxd2.Der
open PositivityTheory.RgTw (Mat)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}

theorem PositivityTheory.RgBcC.Cxd2.Der.hasDerivAt_Fw (lam : Fin n → ℤ) (a b : Fin n) (i j : Jd n lam) :
    HasDerivAt (FwShort lam a b i j)
      ((if a = b then ((dw lam).detShift : ℂ) else 0) * (qPShort lam a b i j).eval 0 + (Polynomial.derivative (qPShort lam a b i j)).eval 0) 0 := by sorry
