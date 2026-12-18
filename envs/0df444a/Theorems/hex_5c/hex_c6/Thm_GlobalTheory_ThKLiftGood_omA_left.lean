-- Prove2me | Theorems.hex_5c.hex_c6.Thm_GlobalTheory_ThKLiftGood_omA_left
-- name    : GlobalTheory.ThKLiftGood.omA_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T05:45:17.07386+00:00
-- url     : https://prove2.me/theorems/5cc6338c-0cc3-5860-9d06-d07ed66f49a4
-- title:
--   Th KLift Good: om A left
-- statement:
--   The Th KLift Good construction uses the om A left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedAdaptedPlaneVanishing.lean#L61-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedAdaptedPlaneVanishing.lean#L61-L66

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftApply
import Definitions.hex_1a.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LactMemFullRk
import Definitions.hex_d0.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneThetaLiftAutomorphic
import Definitions.hex_5e.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsINeZeroKind
import Definitions.hex_b3.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdmissibleFormAdelicThetaSum
import Definitions.hex_fa.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterAtUniformizerNotRootOfUnity
import Definitions.hex_ce.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnitaryCountableDiscreteStatement
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_b3.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalCharactersLinearBarStatement
import Definitions.hex_cd.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLeftInvariantThetaStatement
import Definitions.hex_bc.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLeftInvariantDualStatement
import Definitions.hex_4a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPolDataAlmostAllPlaces
import Definitions.hex_98.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedAdaptedPlaneVanishing
import Theorems.hex_f7.hex_94.Thm_GlobalTheory_SplitTransport_omA_left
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
noncomputable section
open GlobalTheory GlobalTheory.ThKLiftGood
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThKLiftGood.omA_left {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n d : ℕ}
    (ν β : kˣ →* ℂˣ) (g : GL (Fin n) k) (Ψ : Matrix (Fin n) (Fin d) k → ℂ) :
    GlobalTheory.SplitFlip.omA ν β g 1 Ψ = GlobalTheory.FullRankCoinv.lact ν (GlobalTheory.SplitFlip.invT g) Ψ := by sorry
