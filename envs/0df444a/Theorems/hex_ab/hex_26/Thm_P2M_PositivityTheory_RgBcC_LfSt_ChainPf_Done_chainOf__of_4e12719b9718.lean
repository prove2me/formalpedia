-- Prove2me | Theorems.hex_ab.hex_26.Thm_P2M_PositivityTheory_RgBcC_LfSt_ChainPf_Done_chainOf__of_4e12719b9718
-- name    : P2M_PositivityTheory_RgBcC_LfSt_ChainPf_Done_chainOf__of_4e12719b9718
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:38:44.856277+00:00
-- url     : https://prove2.me/theorems/ab260eab-f3ed-5987-a0a2-1cebf4837302
-- title:
--   P2 M Positivity Theory Rg Bc C Lf St Chain Pf Done chain Of  of 4e12719b9718: P2 M Positivity Theory Rg Bc C Lf St Chain Pf Done chain Of  of 4e12719b9718
-- statement:
--   The P2 M Positivity Theory Rg Bc C Lf St Chain Pf Done chain Of  of 4e12719b9718 construction uses the P2 M Positivity Theory Rg Bc C Lf St Chain Pf Done chain Of  of 4e12719b9718 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/GLMatrixDerivatives/ChainOfDone.lean#L18-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/GLMatrixDerivatives/ChainOfDone.lean#L18-L86

import Definitions.hex_b9.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_ChainOfFin
import Definitions.hex_f4.hex_5f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_ChainOfDone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.LfSt PositivityTheory.RgBcC.LfSt.ChainPf PositivityTheory.RgBcC.LfSt.ChainPf.Done
open PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G th tw hb)
open PositivityTheory.RgBcC.LfSt.ChainPf PositivityTheory.RgBcC.LfSt.ChainPf.Eq PositivityTheory.RgBcC.LfSt.ChainPf.Loc
  PositivityTheory.RgBcC.LfSt.ChainPf.DCc PositivityTheory.RgBcC.LfSt.ChainPf.Ker PositivityTheory.RgBcC.LfSt.ChainPf.Gam PositivityTheory.RgBcC.LfSt.ChainPf.Top
  PositivityTheory.RgBcC.LfSt.ChainPf.Fin
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem P2M_PositivityTheory_RgBcC_LfSt_ChainPf_Done_chainOf__of_4e12719b9718 (hDC : DCinCE) (hP : ParamInt) (hA : ActDer) (hI : IBPAct) (hK : KapEquiv) (hU : Unimod)
    (hR : RCalc) (hL : LgFacts) : ChainOf' := by sorry

alias «PositivityTheory».«RgBcC».«LfSt».«ChainPf».«Done».«chainOf'_of» := P2M_PositivityTheory_RgBcC_LfSt_ChainPf_Done_chainOf__of_4e12719b9718
