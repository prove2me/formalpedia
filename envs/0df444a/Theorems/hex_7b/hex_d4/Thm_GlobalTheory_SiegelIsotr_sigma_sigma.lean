-- Prove2me | Theorems.hex_7b.hex_d4.Thm_GlobalTheory_SiegelIsotr_sigma_sigma
-- name    : GlobalTheory.SiegelIsotr.sigma_sigma
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T00:37:33.432707+00:00
-- url     : https://prove2.me/theorems/7bd4cef9-af65-538a-8f23-ffb89c0e8c33
-- title:
--   Siegel Isotr: sigma sigma
-- statement:
--   The Siegel Isotr construction uses the sigma sigma property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairAdaptedMatrixPhaseIdentity.lean#L80-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairAdaptedMatrixPhaseIdentity.lean#L80-L83

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AvgFormApply
import Definitions.hex_84.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulIncMLagP
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAdaptedMatrixPhaseIdentity
import Theorems.hex_df.hex_65.Thm_GlobalTheory_SiegelSet_sigma_sigma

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
open GlobalTheory GlobalTheory.SiegelIsotr
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.SiegelIsotr.sigma_sigma (h : IsCMExt F E σ) (x : E) : σ (σ x) = x := by sorry
