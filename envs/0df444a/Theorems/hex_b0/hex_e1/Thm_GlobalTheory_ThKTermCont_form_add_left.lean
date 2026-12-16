-- Prove2me | Theorems.hex_b0.hex_e1.Thm_GlobalTheory_ThKTermCont_form_add_left
-- name    : GlobalTheory.ThKTermCont.form_add_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:19:32.658067+00:00
-- url     : https://prove2.me/theorems/b0e108af-4e67-5a8f-8f9b-849459b70ac1
-- title:
--   Th KTerm Cont: form add left
-- statement:
--   The Th KTerm Cont construction uses the form add left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairPlaneDescentSixth.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairPlaneDescentSixth.lean#L30-L32

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_7c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdmittedFormEqAdelicThetaDistribution
import Definitions.hex_69.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerComposition
import Definitions.hex_4b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationTriplePeriodCaseASecond
import Definitions.hex_59.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneDecomposition
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_38.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselUnfoldingEvaluationIntegrandContinuousInva
import Definitions.hex_15.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairPlaneDescentThirteenthStatement
import Definitions.hex_e2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairPlaneDescentSixth
import Theorems.hex_e7.hex_67.Thm_GlobalTheory_MixedLagrX_form_add_left
import Theorems.hex_44.hex_3a.Thm_GlobalTheory_PlaneLevi_form_add_left
import Theorems.hex_0b.hex_67.Thm_GlobalTheory_SplitUnitary_form_add_left
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
noncomputable section
open GlobalTheory GlobalTheory.ThKTermCont

theorem GlobalTheory.ThKTermCont.form_add_left {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
    (J : Matrix (Fin n) (Fin n) E) (a b w : Fin n → E) : form σ J (a + b) w = form σ J a w + form σ J b w := by sorry
