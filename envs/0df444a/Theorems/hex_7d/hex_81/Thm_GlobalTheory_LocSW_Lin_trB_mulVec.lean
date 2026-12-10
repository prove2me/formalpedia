-- Prove2me | Theorems.hex_7d.hex_81.Thm_GlobalTheory_LocSW_Lin_trB_mulVec
-- name    : GlobalTheory.LocSW.Lin.trB_mulVec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T20:45:55.330718+00:00
-- url     : https://prove2.me/theorems/7d81a591-dfa1-5898-a3d5-acb77bd41940
-- title:
--   Lin: tr B mul Vec
-- statement:
--   The Lin construction uses the tr B mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsLocallyConstantLinOm.lean#L71-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsLocallyConstantLinOm.lean#L71-L74

import Mathlib
import Definitions.hex_27.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemKFinOfIsLocallyConstant
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantSplitOm
import Definitions.hex_e3.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantLinOm
import Definitions.hex_96.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantLinOm
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_f3.hex_22.Thm_GlobalTheory_HypPair_trB_mulVec
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.WeilM MeasureTheory Matrix ValuativeRel Filter
open scoped Topology
open GlobalTheory GlobalTheory.LocSW GlobalTheory.LocSW.Lin
variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A] {c : A →ₐ[k] A} {δ : A} {β ν κ : Type} [Fintype β]
  [DecidableEq β] [Fintype ν] [DecidableEq ν] [Fintype κ] {JB : Matrix β β A} [Invertible (2 : k)]
omit [DecidableEq β] [Invertible (2 : k)]

theorem GlobalTheory.LocSW.Lin.trB_mulVec {γ γ' : Type} [Fintype γ] [Fintype γ'] (M : Matrix β γ A) (N : Matrix β γ' A) (u : γ → A) (v : γ' → A) :
    trB c JB (M *ᵥ u) (N *ᵥ v) = -Algebra.trace k A (u ⬝ᵥ (Mᵀ * JB * N.map c) *ᵥ fun i => c (v i)) := by sorry
