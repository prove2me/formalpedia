-- Prove2me | Theorems.hex_b3.hex_52.Thm_P2M_GlobalTheory_SympRestrict_hTens_eq_trace__3a1b8ee73a74
-- name    : P2M_GlobalTheory_SympRestrict_hTens_eq_trace__3a1b8ee73a74
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T00:51:16.687313+00:00
-- url     : https://prove2.me/theorems/b352a2ef-b2dc-5dab-bfb1-f934c5b91f00
-- title:
--   P2 M Global Theory Symp Restrict h Tens eq trace  3a1b8ee73a74: P2 M Global Theory Symp Restrict h Tens eq trace  3a1b8ee73a74
-- statement:
--   The P2 M Global Theory Symp Restrict h Tens eq trace  3a1b8ee73a74 construction uses the P2 M Global Theory Symp Restrict h Tens eq trace  3a1b8ee73a74 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HTensEqTrace.lean#L14-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HTensEqTrace.lean#L14-L25

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRel
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPApply
import Definitions.hex_2b.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HTensEqTrace
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ArchSch
noncomputable section
open GlobalTheory GlobalTheory.SympRestrict

theorem P2M_GlobalTheory_SympRestrict_hTens_eq_trace__3a1b8ee73a74 {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (c : A →ₐ[R] A) {α β : Type} [Fintype α]
    [Fintype β] (JA : Matrix α α A) (JB : Matrix β β A) (x y : Matrix α β A) :
    GlobalTheory.WeilM.hTens c JA JB x y = (xᵀ * JA * y.map c * JBᵀ).trace := by sorry

alias «GlobalTheory».«SympRestrict».«hTens_eq_trace'» := P2M_GlobalTheory_SympRestrict_hTens_eq_trace__3a1b8ee73a74
