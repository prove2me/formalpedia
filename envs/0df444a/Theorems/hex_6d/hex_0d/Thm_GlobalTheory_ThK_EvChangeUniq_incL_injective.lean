-- Prove2me | Theorems.hex_6d.hex_0d.Thm_GlobalTheory_ThK_EvChangeUniq_incL_injective
-- name    : GlobalTheory.ThK.EvChangeUniq.incL_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:38:13.285155+00:00
-- url     : https://prove2.me/theorems/6d0dbe0d-dce8-5acc-bff4-f9630f7cb439
-- title:
--   Ev Change Uniq: inc L injective
-- statement:
--   The Ev Change Uniq construction uses the inc L injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairEvaluationSelfLinear.lean#L87-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairEvaluationSelfLinear.lean#L87-L90

import Mathlib
import Definitions.hex_cf.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajINonneg
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_35.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerSkewPlaneUniqueDual
import Definitions.hex_b5.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerInvariantFunctionalsLagrangian
import Definitions.hex_86.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairEvaluationSelfLinear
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay GlobalTheory.ThKTorus
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.EvChangeUniq
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ThK.EvChangeUniq.incL_injective (n d : ℕ) : Function.Injective (incL F E n d) := by sorry
