-- Prove2me | Theorems.hex_a5.hex_35.Thm_P2M_GlobalTheory_HilbertThetaSeries_ArchLift_im_pos__3c45527bd693
-- name    : P2M_GlobalTheory_HilbertThetaSeries_ArchLift_im_pos__3c45527bd693
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T14:20:28.487883+00:00
-- url     : https://prove2.me/theorems/a5350c42-a1ab-5231-be32-9cf65179dd84
-- title:
--   P2 M Global Theory Hilbert Theta Series Arch Lift im pos  3c45527bd693: P2 M Global Theory Hilbert Theta Series Arch Lift im pos  3c45527bd693
-- statement:
--   The P2 M Global Theory Hilbert Theta Series Arch Lift im pos  3c45527bd693 construction uses the P2 M Global Theory Hilbert Theta Series Arch Lift im pos  3c45527bd693 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/HilbertSlashEvalSmoothWeightLowering.lean#L58-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/HilbertSlashEvalSmoothWeightLowering.lean#L58-L67

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_f8.hex_d1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_HilbertSlashEvalSmoothWeightLowering
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix
open UpperHalfPlane hiding I
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.ArchLift

theorem P2M_GlobalTheory_HilbertThetaSeries_ArchLift_im_pos__3c45527bd693 {a b c d : ℝ} (h : 0 < a * d - b * c) :
    0 < (((a : ℂ) * Complex.I + b) * ((c : ℂ) * Complex.I + d)⁻¹).im := by sorry

alias «GlobalTheory».«HilbertThetaSeries».«ArchLift».«im_pos'» := P2M_GlobalTheory_HilbertThetaSeries_ArchLift_im_pos__3c45527bd693
