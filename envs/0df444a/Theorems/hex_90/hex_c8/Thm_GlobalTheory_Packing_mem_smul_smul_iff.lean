-- Prove2me | Theorems.hex_90.hex_c8.Thm_GlobalTheory_Packing_mem_smul_smul_iff
-- name    : GlobalTheory.Packing.mem_smul_smul_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T06:04:23.209641+00:00
-- url     : https://prove2.me/theorems/90c8fa1b-221a-5293-8ff2-a5dae964b7fe
-- title:
--   Packing: mem smul smul iff
-- statement:
--   The Packing construction uses the mem smul smul iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PackingCountInequivalentDiscreteSubgroup.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PackingCountInequivalentDiscreteSubgroup.lean#L12-L15

import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_3b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PackingCountInequivalentDiscreteSubgroup
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine GlobalTheory.SphEis
open GlobalTheory.ResLine (IsHt SemiLat)
open GlobalTheory.Doubling (absE npow)
open Formalism.UG (cT bc)
open scoped Pointwise
open GlobalTheory GlobalTheory.Packing

theorem GlobalTheory.Packing.mem_smul_smul_iff {G : Type} [Group G] (Λ : Subgroup G) (γ : Λ) (t x : G) (U : Set G) :
    x ∈ γ • (t • U) ↔ t⁻¹ * ((γ : G)⁻¹ * x) ∈ U := by sorry
