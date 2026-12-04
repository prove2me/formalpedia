-- Prove2me | Theorems.hex_bd.hex_90.Thm_P2M_Formalism_L2_SG_Pf_RowForm_ClassFrameOO2Aux_hJ_swap__8e7cff31dd66
-- name    : P2M_Formalism_L2_SG_Pf_RowForm_ClassFrameOO2Aux_hJ_swap__8e7cff31dd66
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T19:35:59.789151+00:00
-- url     : https://prove2.me/theorems/bd909153-3773-52e7-bf24-67afdade35bf
-- title:
--   P2 M Formalism L2 SG Pf Row Form Class Frame OO2 Aux h J swap  8e7cff31dd66: P2 M Formalism L2 SG Pf Row Form Class Frame OO2 Aux h J swap  8e7cff31dd66
-- statement:
--   The P2 M Formalism L2 SG Pf Row Form Class Frame OO2 Aux h J swap  8e7cff31dd66 construction uses the P2 M Formalism L2 SG Pf Row Form Class Frame OO2 Aux h J swap  8e7cff31dd66 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/OrthogonalComplementRational.lean#L89-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/OrthogonalComplementRational.lean#L89-L93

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

theorem P2M_Formalism_L2_SG_Pf_RowForm_ClassFrameOO2Aux_hJ_swap__8e7cff31dd66 {n : ℕ} (ε : Fin n → Bool) (x y : Fin n → ℂ) : hJ ε y x = star (hJ ε x y) := by sorry

alias «Formalism».«L2».«SG».«Pf».«RowForm».«ClassFrameOO2Aux».«hJ_swap'» := P2M_Formalism_L2_SG_Pf_RowForm_ClassFrameOO2Aux_hJ_swap__8e7cff31dd66
