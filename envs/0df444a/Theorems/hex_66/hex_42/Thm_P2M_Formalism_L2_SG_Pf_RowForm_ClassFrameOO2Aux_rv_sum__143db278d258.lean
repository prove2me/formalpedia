-- Prove2me | Theorems.hex_66.hex_42.Thm_P2M_Formalism_L2_SG_Pf_RowForm_ClassFrameOO2Aux_rv_sum__143db278d258
-- name    : P2M_Formalism_L2_SG_Pf_RowForm_ClassFrameOO2Aux_rv_sum__143db278d258
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T17:47:51.17344+00:00
-- url     : https://prove2.me/theorems/664273e7-37eb-5687-9c17-9a50364ccf35
-- title:
--   P2 M Formalism L2 SG Pf Row Form Class Frame OO2 Aux rv sum  143db278d258: P2 M Formalism L2 SG Pf Row Form Class Frame OO2 Aux rv sum  143db278d258
-- statement:
--   The P2 M Formalism L2 SG Pf Row Form Class Frame OO2 Aux rv sum  143db278d258 construction uses the P2 M Formalism L2 SG Pf Row Form Class Frame OO2 Aux rv sum  143db278d258 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/OrthogonalComplementRational.lean#L143-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/OrthogonalComplementRational.lean#L143-L145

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

theorem P2M_Formalism_L2_SG_Pf_RowForm_ClassFrameOO2Aux_rv_sum__143db278d258 {ι : Type*} (s : Finset ι) (v : NumberField.InfinitePlace X.B.I.F) (x : ι → Fin X.B.I.n → X.B.I.E) :
    rv X.B.I v (∑ i ∈ s, x i) = ∑ i ∈ s, rv X.B.I v (x i) := by sorry

alias «Formalism».«L2».«SG».«Pf».«RowForm».«ClassFrameOO2Aux».«rv_sum'» := P2M_Formalism_L2_SG_Pf_RowForm_ClassFrameOO2Aux_rv_sum__143db278d258
