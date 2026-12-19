-- Prove2me | Theorems.hex_d3.hex_5b.Thm_GlobalTheory_ThK_ConeV_polData_le_schA
-- name    : GlobalTheory.ThK.ConeV.polData_le_schA
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T23:20:49.599706+00:00
-- url     : https://prove2.me/theorems/d35b2d1f-871e-5fee-a51f-9045498d4db4
-- title:
--   Cone V: pol Data le sch A
-- statement:
--   The Cone V construction uses the pol Data le sch A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBExistsNonzeroCoefficient.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBExistsNonzeroCoefficient.lean#L23-L27

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_43.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneEvaluationConstantStatement
import Definitions.hex_45.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBTripleConstantTermStatement
import Definitions.hex_24.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicVectorRationalOrbitStatement
import Definitions.hex_2e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBTripleIntegralStatement
import Definitions.hex_55.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBTripleVanishingStatement
import Definitions.hex_61.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBExistsNonzeroCoefficient
import Theorems.hex_0a.hex_53.Thm_GlobalTheory_ConeMeasV_polData_le_schA
import Theorems.hex_d9.hex_64.Thm_GlobalTheory_ThK_StabInv_polData_le_schA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.ConeV
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThK.ConeV.polData_le_schA {n d : ℕ} {X : Spc F E n} {W : Spc F E d} (B : Base F E) (M : Model σ X W)
    (hM : M.IsGood B.ψ) : PolData B M ≤ schA F (Fin n × Fin d) := by sorry
