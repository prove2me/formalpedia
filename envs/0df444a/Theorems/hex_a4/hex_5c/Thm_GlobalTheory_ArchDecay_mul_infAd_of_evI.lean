-- Prove2me | Theorems.hex_a4.hex_5c.Thm_GlobalTheory_ArchDecay_mul_infAd_of_evI
-- name    : GlobalTheory.ArchDecay.mul_infAd_of_evI
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:13:12.804485+00:00
-- url     : https://prove2.me/theorems/a45cf072-42aa-5c72-b82d-2fca43073c3f
-- title:
--   Arch Decay: mul inf Ad of ev I
-- statement:
--   The Arch Decay construction uses the mul inf Ad of ev I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanCoordsMovedStaySupportedAndRecovered.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanCoordsMovedStaySupportedAndRecovered.lean#L20-L27

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_86.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WordAppend
import Definitions.hex_9d.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppSmul
import Definitions.hex_0d.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanCoordsMovedStaySupportedAndRecovered
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct NNReal Matrix
open scoped Classical
open GlobalTheory.ArchDecay
open GlobalTheory GlobalTheory.ArchDecay

theorem GlobalTheory.ArchDecay.mul_infAd_of_evI {F : Type} [Field F] [NumberField F] (u : AF F) (hu : evI F u = 0)
    (α : mixedEmbedding.mixedSpace F) : u * infAd F α = 0 := by sorry
