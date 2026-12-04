-- Prove2me | Theorems.hex_91.hex_ea.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameOO2Aux_secondNormal_rational
-- name    : Formalism.L2.SG.Pf.RowForm.ClassFrameOO2Aux.secondNormal_rational
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T17:53:50.524457+00:00
-- url     : https://prove2.me/theorems/91ea6c6e-7aa4-5a85-8553-5846df6eb09a
-- title:
--   Class Frame OO2 Aux: second Normal rational
-- statement:
--   The Class Frame OO2 Aux construction uses the second Normal rational property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/OrthogonalComplementRational.lean#L254-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/OrthogonalComplementRational.lean#L254-L259

import Mathlib
import Definitions.hex_8d.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameOO1FrameValPiIso
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_76.hex_71.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_OrthogonalComplementRational
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm Formalism.L2.SG.Pf.RowForm.ClassFrameOO2Aux
open Module
open scoped Matrix
variable {D : Formalism.BasicNotions.D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
variable (u u' : D.what₂.Word) (v : NumberField.InfinitePlace X.B.I.F)

theorem Formalism.L2.SG.Pf.RowForm.ClassFrameOO2Aux.secondNormal_rational (M Mi : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) :
    ClassFrameUnitaryProducts.nrm2 (X.B.I.ε v) (Formalism.L2.SG.RealObj.frm X u 1 v) (Formalism.L2.SG.RealObj.frm X u' 1 v) (rl X v M)
        (rl X v Mi) (X.wfr u' v) = Formalism.L2.SG.RealObj.wCoord (X.B.I.ε v) (X.wfr u' v) (rv X.B.I v (nu2E X u u' M Mi)) := by sorry
