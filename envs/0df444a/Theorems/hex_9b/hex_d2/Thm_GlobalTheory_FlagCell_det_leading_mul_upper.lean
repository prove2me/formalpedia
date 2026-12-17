-- Prove2me | Theorems.hex_9b.hex_d2.Thm_GlobalTheory_FlagCell_det_leading_mul_upper
-- name    : GlobalTheory.FlagCell.det_leading_mul_upper
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:24:26.015552+00:00
-- url     : https://prove2.me/theorems/9bd2905c-36e3-597f-93e0-4a0161c02415
-- title:
--   Flag Cell: det leading mul upper
-- statement:
--   The Flag Cell construction uses the det leading mul upper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MinorsNonzeroAe.lean#L24-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MinorsNonzeroAe.lean#L24-L44

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_c1.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobianDensityHermitianMetrics
import Definitions.hex_3c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobiDensityWeightedThetaIntegralZero
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree
import Definitions.hex_dc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeWeightedRootProductSum
import Definitions.hex_45.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniREqUni
import Definitions.hex_e5.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentTriangularFactor
import Definitions.hex_85.hex_81.Def_ReciprocityTheory_SemistableReduction_AeBlockSphereEvalNeZero
import Definitions.hex_be.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinorsNonzeroAe
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_30.hex_46.Thm_GlobalTheory_FlagChain_IsCov_id
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory Matrix
open GlobalTheory GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.VdmRec GlobalTheory.ArchLim
open GlobalTheory.MixDens (emb jacDens)
open GlobalTheory.FlagFibre (Low uni)
open GlobalTheory.FlagFormDeg (apolar)
open ReciprocityTheory.L2DbarEstimates (V cHess bas)
open scoped ContDiff ComplexOrder Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagCell

theorem GlobalTheory.FlagCell.det_leading_mul_upper {R : Type} [CommRing R] {m : ℕ} (A B : Matrix (Fin m) (Fin m) R)
    (hB : B.BlockTriangular id) (l : Fin (m + 1)) :
    ((A * B).submatrix (Fin.castLE l.is_le) (Fin.castLE l.is_le)).det =
      (A.submatrix (Fin.castLE l.is_le) (Fin.castLE l.is_le)).det *
        (B.submatrix (Fin.castLE l.is_le) (Fin.castLE l.is_le)).det := by sorry
