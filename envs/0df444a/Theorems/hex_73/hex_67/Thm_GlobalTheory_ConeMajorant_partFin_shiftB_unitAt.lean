-- Prove2me | Theorems.hex_73.hex_67.Thm_GlobalTheory_ConeMajorant_partFin_shiftB_unitAt
-- name    : GlobalTheory.ConeMajorant.partFin_shiftB_unitAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:17:13.418512+00:00
-- url     : https://prove2.me/theorems/73675c69-359b-56f4-8f94-399b8e7deb06
-- title:
--   Cone Majorant: part Fin shift B unit At
-- statement:
--   The Cone Majorant construction uses the part Fin shift B unit At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawTypeBStabilizerEvaluation.lean#L139-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawTypeBStabilizerEvaluation.lean#L139-L145

import Mathlib
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_8d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TmulMemLocId
import Definitions.hex_10.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaStabilizerExists
import Definitions.hex_cd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExists
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_e4.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentActionFiniteSetSchwartzInvariant
import Definitions.hex_91.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompMemOfIsStab
import Definitions.hex_0b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyCompFinMemIntLocAdele
import Definitions.hex_e5.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchOperatorCompactUnitaryW
import Definitions.hex_2e.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepIntertwinesAction
import Definitions.hex_bd.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionRestrictedProductStatement
import Definitions.hex_7f.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOperatorFixesIntegralIndicatorStatement
import Definitions.hex_80.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedVacuumFixedByStabilizerStatement
import Definitions.hex_73.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBEvaluationInfinitePart
import Definitions.hex_cd.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalStabilizerLocallyConstantStatement
import Definitions.hex_a4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalPartPlace
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOperatorIdeleConstant
import Definitions.hex_78.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerGlobalEval
import Definitions.hex_65.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableIdelesPowerDecay
import Definitions.hex_16.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousUnitaryOneParameterRealPlaceComponent
import Definitions.hex_a7.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeBStabilizerEvaluation
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB
open scoped Classical nonZeroDivisors TensorProduct
open GlobalTheory.Doubling (absE)
open GlobalTheory.LocIdeal (locId tmul_mem_locId)
open GlobalTheory.ThK.ConeEuler
open GlobalTheory.TruncFix (truncU)
noncomputable section
open GlobalTheory GlobalTheory.ConeMajorant
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ConeMajorant.partFin_shiftB_unitAt {n d n₁ d₁ : ℕ} (H : Plane E n n₁) (H' : Plane E d d₁) (v : Pl F) (l : (AE F E)ˣ) :
    partFin v (shiftB σ H H' (unitAt E v l)) = partFin v (shiftB σ H H' l) := by sorry
