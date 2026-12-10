-- Prove2me | Theorems.hex_74.hex_24.Thm_GlobalTheory_WeilContF_adeleJoin_zero_zero
-- name    : GlobalTheory.WeilContF.adeleJoin_zero_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T06:13:02.227245+00:00
-- url     : https://prove2.me/theorems/7424b4e2-171d-5c1a-9c8b-491ff4a9bc03
-- title:
--   Weil Cont F: adele Join zero zero
-- statement:
--   The Weil Cont F construction uses the adele Join zero zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalFiniteDimensionalFinitePartsWeilTrans.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalFiniteDimensionalFinitePartsWeilTrans.lean#L18-L22

import Mathlib
import Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransportF
import Definitions.hex_ac.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsContOnOfLocal
import Definitions.hex_fc.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportedWeilDatumCMPreservesSchwartzHeisenberStatement
import Definitions.hex_60.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicAdelicSchwartzFiniteCosetDecompositionStatement
import Definitions.hex_c5.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenSubgroupsSchroedingerFixContinuousCharStatement
import Definitions.hex_d7.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNhdsTransportedActionFinitePointPreimageStatement
import Definitions.hex_6f.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactAnnihilatorOpenSubgroupFiniteAdelesStatement
import Definitions.hex_8d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalFiniteDimensionalFinitePartsWeilTrans
import Theorems.hex_e3.hex_a9.Thm_GlobalTheory_WeilTransNbhd_adeleJoin_zero_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.WeilContF

theorem GlobalTheory.WeilContF.adeleJoin_zero_zero (F : Type) [Field F] [NumberField F] (κ : Type) :
    GlobalTheory.WeilCont.adeleJoin F (0 : κ → mixedEmbedding.mixedSpace F) 0 = 0 := by sorry
