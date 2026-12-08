-- Prove2me | Theorems.hex_7c.hex_33.Thm_GlobalTheory_HCA_glLap_glRes
-- name    : GlobalTheory.HCA.glLap_glRes
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T02:49:20.262052+00:00
-- url     : https://prove2.me/theorems/7c337f18-d82f-5bde-b3bb-3479c4ebcab3
-- title:
--   HCA: gl Lap gl Res
-- statement:
--   The HCA construction uses the gl Lap gl Res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LaplacianPolynomialKernelOfPolynomialLaplacian.lean#L92-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LaplacianPolynomialKernelOfPolynomialLaplacian.lean#L92-L104

import Mathlib
import Definitions.hex_cc.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlRes
import Definitions.hex_87.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealBasisGlLieAlgebraSumSqElementaryStatement
import Definitions.hex_9c.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealPointsRestrictionSmoothRightDerivEqStatement
import Definitions.hex_af.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothFunAndRightDerivEqLeftInvariantVectorFieStatement
import Definitions.hex_14.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsExpLieAlgebraComplexUnits
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_36.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasKOp
import Definitions.hex_cd.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaplacianPolynomialKernelOfPolynomialLaplacian
import Theorems.hex_e5.hex_be.Thm_GlobalTheory_T_realPointsRestriction_smooth_rightDeriv_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.HCA GroundTheory.Automorphic GlobalTheory.HCAlpha
open scoped ContDiff
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.HCA
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.HCA.glLap_glRes (φ : Sm E a) (x : GA E a) :
    glLap E a ⟨glRes φ.1 x, (GlobalTheory.T.realPointsRestriction_smooth_rightDeriv_eq E a φ x).1⟩ = ⟨glRes (lapOp E a φ).1 x, (GlobalTheory.T.realPointsRestriction_smooth_rightDeriv_eq E a _ x).1⟩ := by sorry
