-- Prove2me | Theorems.hex_60.hex_5e.Thm_GlobalTheory_ThKTermX_form_add_left
-- name    : GlobalTheory.ThKTermX.form_add_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:16:52.943642+00:00
-- url     : https://prove2.me/theorems/605e4f38-0f04-59e9-bf54-1fe6cae8bbe8
-- title:
--   Th KTerm X: form add left
-- statement:
--   The Th KTerm X construction uses the form add left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairPlaneDescentSecond.lean#L40-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairPlaneDescentSecond.lean#L40-L42

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ef.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondConfigurationTripleCompatible
import Definitions.hex_59.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneDecomposition
import Definitions.hex_66.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCocompactInArithmetic
import Definitions.hex_2e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairPlaneDescentNinthStatement
import Definitions.hex_65.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairPlaneDescentTenthStatement
import Definitions.hex_9f.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairPlaneDescentSecond
import Theorems.hex_74.hex_4e.Thm_GlobalTheory_AdaptedPlaneIdeal_form_add_left
import Theorems.hex_e7.hex_67.Thm_GlobalTheory_MixedLagrX_form_add_left
import Theorems.hex_44.hex_3a.Thm_GlobalTheory_PlaneLevi_form_add_left
import Theorems.hex_0b.hex_67.Thm_GlobalTheory_SplitUnitary_form_add_left
import Theorems.hex_b1.hex_7c.Thm_GlobalTheory_UnipThetaTermX_form_add_left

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
attribute [local instance] GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.measUA
attribute [local instance] borelUAX
noncomputable section
open GlobalTheory GlobalTheory.ThKTermX
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThKTermX.form_add_left {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (a b c : Fin n → E) :
    form σ J (a + b) c = form σ J a c + form σ J b c := by sorry
