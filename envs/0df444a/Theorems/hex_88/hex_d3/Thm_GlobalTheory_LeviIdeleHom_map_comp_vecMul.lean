-- Prove2me | Theorems.hex_88.hex_d3.Thm_GlobalTheory_LeviIdeleHom_map_comp_vecMul
-- name    : GlobalTheory.LeviIdeleHom.map_comp_vecMul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:12:08.690573+00:00
-- url     : https://prove2.me/theorems/88d31d6a-e1f6-5169-934a-79869f50def7
-- title:
--   Levi Idele Hom: map comp vec Mul
-- statement:
--   The Levi Idele Hom construction uses the map comp vec Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousLeviIdeleHomExists.lean#L117-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousLeviIdeleHomExists.lean#L117-L118

import Mathlib
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Definitions.hex_80.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLeviIdeleHomExists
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
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LeviIdeleHom
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open Matrix

theorem GlobalTheory.LeviIdeleHom.map_comp_vecMul {R S : Type*} [CommRing R] [CommRing S] {n m : Type*} [Fintype n] (f : R →+* S)
    (M : Matrix n m R) (v : n → R) : (f ∘ v) ᵥ* M.map f = f ∘ (v ᵥ* M) := by sorry
