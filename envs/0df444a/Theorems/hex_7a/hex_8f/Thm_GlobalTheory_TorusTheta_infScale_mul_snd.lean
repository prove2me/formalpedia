-- Prove2me | Theorems.hex_7a.hex_8f.Thm_GlobalTheory_TorusTheta_infScale_mul_snd
-- name    : GlobalTheory.TorusTheta.infScale_mul_snd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T22:57:03.48842+00:00
-- url     : https://prove2.me/theorems/7a8f83dd-ef89-5120-b7fb-4111b0e63af4
-- title:
--   Torus Theta: inf Scale mul snd
-- statement:
--   The Torus Theta construction uses the inf Scale mul snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvIInfScaleMul.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvIInfScaleMul.lean#L20-L22

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d6.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvIInfScaleMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.TorusTheta
variable (F : Type) [Field F] [NumberField F]

theorem GlobalTheory.TorusTheta.infScale_mul_snd (s : ℝ) (x : AF F) : (infScale F s * x).2 = x.2 := by sorry
