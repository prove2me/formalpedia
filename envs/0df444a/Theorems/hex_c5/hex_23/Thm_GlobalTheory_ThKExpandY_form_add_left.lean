-- Prove2me | Theorems.hex_c5.hex_23.Thm_GlobalTheory_ThKExpandY_form_add_left
-- name    : GlobalTheory.ThKExpandY.form_add_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T17:09:14.351886+00:00
-- url     : https://prove2.me/theorems/c52317de-c53a-5d43-bd5a-8bf0dcb703f3
-- title:
--   Th KExpand Y: form add left
-- statement:
--   The Th KExpand Y construction uses the form add left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairPlaneDimension.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairPlaneDimension.lean#L27-L29

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_62.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationMapAdaptedPlaneContinuous
import Definitions.hex_27.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveHomogeneousFunctionalLinearStatement
import Definitions.hex_b8.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlanePairDecompositionStatement
import Definitions.hex_29.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairPlaneIntertwiningIntegralStatement
import Definitions.hex_a9.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairPlaneLocalFunctionalIdentityStatement
import Definitions.hex_03.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairPlaneDimension
import Theorems.hex_74.hex_4e.Thm_GlobalTheory_AdaptedPlaneIdeal_form_add_left
import Theorems.hex_0b.hex_67.Thm_GlobalTheory_SplitUnitary_form_add_left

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
open GlobalTheory GlobalTheory.ThKExpandY
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThKExpandY.form_add_left {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (a b y : Fin n → E) :
    form σ J (a + b) y = form σ J a y + form σ J b y := by sorry
