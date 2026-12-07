-- Prove2me | Theorems.hex_d3.hex_1b.Thm_GlobalTheory_ThetaFree_actAB_smul
-- name    : GlobalTheory.ThetaFree.actAB_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:14:37.871611+00:00
-- url     : https://prove2.me/theorems/d31b6c65-3f6c-5b87-97f2-7503093b7c94
-- title:
--   Theta Free: act AB smul
-- statement:
--   The Theta Free construction uses the act AB smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaModerateGrowth.lean#L35-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaModerateGrowth.lean#L35-L38

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_af.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DHRealAdSmul
import Definitions.hex_f0.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchAt
import Definitions.hex_65.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeakExponentialActionOnFockVectors
import Definitions.hex_fa.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchHeisenbergDerivativesExistStatement
import Definitions.hex_e4.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SobolevUniformBoundPeriodicStatement
import Definitions.hex_a4.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicityLevelHeightBound
import Definitions.hex_23.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergDerivativePreservesSchwartz
import Definitions.hex_f7.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergWordL2Bound
import Definitions.hex_59.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormMixedEmbeddingNatMulLe
import Definitions.hex_ec.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormArchLeSupInfinite
import Definitions.hex_5c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchBoundUnitaryAction
import Definitions.hex_5a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchBoundCoordinates
import Definitions.hex_97.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchBoundLinearCoordinates
import Definitions.hex_5a.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchBoundLinearMatrix
import Definitions.hex_8d.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardCharacterTrivialImpliesIntegralTrace
import Definitions.hex_c1.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceDualLatticeBoundedDenominator
import Definitions.hex_fb.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaModerateGrowth
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThetaDecay GlobalTheory.ThetaDenom
open scoped TensorProduct NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.ThetaFree

theorem GlobalTheory.ThetaFree.actAB_smul {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    {n d : ℕ} {JX : Matrix (Fin n) (Fin n) E} {JW : Matrix (Fin d) (Fin d) E} (p : UA σ JX × UA σ JW) (a : AF F)
    (u : Matrix (Fin n) (Fin d) (AE F E)) : actAB (cA σ) p (a • u) = a • actAB (cA σ) p u := by sorry
