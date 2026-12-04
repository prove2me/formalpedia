-- Prove2me | Theorems.hex_51.hex_fc.Thm_P2M_Formalism_L2_SG_Pf_RowForm_ClassFrameOO2Aux_rv_sub__4679b82e65ea
-- name    : P2M_Formalism_L2_SG_Pf_RowForm_ClassFrameOO2Aux_rv_sub__4679b82e65ea
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T19:36:00.958089+00:00
-- url     : https://prove2.me/theorems/51fc74b6-a0ba-5bc4-bfc2-a424637fedb3
-- title:
--   P2 M Formalism L2 SG Pf Row Form Class Frame OO2 Aux rv sub  4679b82e65ea: P2 M Formalism L2 SG Pf Row Form Class Frame OO2 Aux rv sub  4679b82e65ea
-- statement:
--   The P2 M Formalism L2 SG Pf Row Form Class Frame OO2 Aux rv sub  4679b82e65ea construction uses the P2 M Formalism L2 SG Pf Row Form Class Frame OO2 Aux rv sub  4679b82e65ea property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/OrthogonalComplementRational.lean#L135-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/OrthogonalComplementRational.lean#L135-L137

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

theorem P2M_Formalism_L2_SG_Pf_RowForm_ClassFrameOO2Aux_rv_sub__4679b82e65ea (v : NumberField.InfinitePlace X.B.I.F) (x y : Fin X.B.I.n → X.B.I.E) :
    rv X.B.I v (x - y) = rv X.B.I v x - rv X.B.I v y := by sorry

alias «Formalism».«L2».«SG».«Pf».«RowForm».«ClassFrameOO2Aux».«rv_sub'» := P2M_Formalism_L2_SG_Pf_RowForm_ClassFrameOO2Aux_rv_sub__4679b82e65ea
