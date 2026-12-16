-- Prove2me | Theorems.hex_81.hex_10.Thm_GlobalTheory_Fc_R1_ZLAt_lPrj_surj_at
-- name    : GlobalTheory.Fc.R1.ZLAt.lPrj_surj_at
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:23:17.25648+00:00
-- url     : https://prove2.me/theorems/8110a970-1cea-541d-a0bc-2a874b3a6e03
-- title:
--   ZLAt: l Prj surj at
-- statement:
--   The ZLAt construction uses the l Prj surj at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LPrjSurjAt.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LPrjSurjAt.lean#L8-L11

import Mathlib
import Definitions.hex_09.hex_06.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_CountsIrreducibilityConstants
import Definitions.hex_76.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LPrjSurjective
import Definitions.hex_04.hex_71.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LPrjSurjAt
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_0c.hex_45.Thm_Formalism_MainNotions_G_ExtremalProjector_R1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Pk Formalism.MainNotions.Lnk Formalism.MainNotions.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory Formalism.MainNotions.RT GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Fc
open GlobalTheory GlobalTheory.Fc GlobalTheory.Fc.R1 GlobalTheory.Fc.R1.ZLAt

theorem GlobalTheory.Fc.R1.ZLAt.lPrj_surj_at {D : D7} {O : Obj D} {c : ℝ} (b : Bundle D O c) (k : Fin D.R.m) :
    Function.Surjective (Formalism.L2.DIV.lPrj D b.P.A3.A b.P.P0 b.P.ψ0 (b.P.A3.fam3.toSub2 b.P.Zs) k b.P.A3.A.μ0).mulVec := by sorry
