-- Prove2me | Theorems.hex_85.hex_5d.Thm_GlobalTheory_SkewDetParity_form_cols
-- name    : GlobalTheory.SkewDetParity.form_cols
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T16:49:00.794258+00:00
-- url     : https://prove2.me/theorems/855dc7ca-eb01-5b79-b022-95d4afcab141
-- title:
--   Skew Det Parity: form cols
-- statement:
--   The Skew Det Parity construction uses the form cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewHermitianDetEqUnitMulNormAtInert.lean#L83-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewHermitianDetEqUnitMulNormAtInert.lean#L83-L89

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_be.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweDualityGL_c4f3064dc8a43034
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_56.hex_8a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ComplementaryThetaInert_f980e4d7288fd492
import Definitions.hex_24.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianFormFiniteZerosOnLineCmExt
import Definitions.hex_02.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationAlgHomEqOfInertPrimeStatement
import Definitions.hex_56.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationAlgebraMapEqOfInertPlaceStatement
import Definitions.hex_2a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInverseDifferentMaxValuationStatement
import Definitions.hex_a6.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalBasisAtPrimeOfIsLatticeStatement
import Definitions.hex_23.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegerDenominatorNotMemOfValuationLeOneStatement
import Definitions.hex_7f.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonDenominatorConjLocalCoordsLatticeStatement
import Definitions.hex_7f.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLatticeInverseGramLocalBasisIntegralStatement
import Definitions.hex_75.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianDetEqUnitMulNormAtInert
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.SkewDetParity
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.SkewDetParity.form_cols (σ : E →ₐ[F] E) {n : ℕ} (J X : Matrix (Fin n) (Fin n) E) (i j : Fin n) :
    (Xᵀ * J * X.map σ) i j = form σ J (fun k => X k i) (fun k => X k j) := by sorry
