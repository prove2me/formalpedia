-- Prove2me | Theorems.hex_73.hex_4e.Thm_P2M_GlobalTheory_FourierIsolation_evI_realAd_mul__53070fde03f2
-- name    : P2M_GlobalTheory_FourierIsolation_evI_realAd_mul__53070fde03f2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:31:00.522485+00:00
-- url     : https://prove2.me/theorems/734e51a6-8cd5-50d1-800a-d4a7f02075d9
-- title:
--   P2 M Global Theory Fourier Isolation ev I real Ad mul  53070fde03f2: P2 M Global Theory Fourier Isolation ev I real Ad mul  53070fde03f2
-- statement:
--   The P2 M Global Theory Fourier Isolation ev I real Ad mul  53070fde03f2 construction uses the P2 M Global Theory Fourier Isolation ev I real Ad mul  53070fde03f2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourierCoeffZeroOfVanishing.lean#L188-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourierCoeffZeroOfVanishing.lean#L188-L191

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

theorem P2M_GlobalTheory_FourierIsolation_evI_realAd_mul__53070fde03f2 (t : ℝ) (c : AF F) : evI F (realAd F t * c) = t • evI F c := by sorry

alias «GlobalTheory».«FourierIsolation».«evI_realAd_mul'» := P2M_GlobalTheory_FourierIsolation_evI_realAd_mul__53070fde03f2
