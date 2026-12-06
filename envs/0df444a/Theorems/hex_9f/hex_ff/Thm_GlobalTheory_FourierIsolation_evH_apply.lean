-- Prove2me | Theorems.hex_9f.hex_ff.Thm_GlobalTheory_FourierIsolation_evH_apply
-- name    : GlobalTheory.FourierIsolation.evH_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:00:49.459476+00:00
-- url     : https://prove2.me/theorems/9fff2044-d31c-5c2f-907d-2f3c325d8f8d
-- title:
--   Fourier Isolation: ev H apply
-- statement:
--   The Fourier Isolation construction uses the ev H apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourierCoeffZeroOfVanishing.lean#L186-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourierCoeffZeroOfVanishing.lean#L186-L186

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_8b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierCoeffZeroOfVanishing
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
open GlobalTheory GlobalTheory.FourierIsolation
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.FourierIsolation.evH_apply (a : AF F) : evH a = evI F a := by sorry
