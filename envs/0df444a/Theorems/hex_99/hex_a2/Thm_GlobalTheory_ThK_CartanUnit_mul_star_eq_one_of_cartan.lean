-- Prove2me | Theorems.hex_99.hex_a2.Thm_GlobalTheory_ThK_CartanUnit_mul_star_eq_one_of_cartan
-- name    : GlobalTheory.ThK.CartanUnit.mul_star_eq_one_of_cartan
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:51:56.143941+00:00
-- url     : https://prove2.me/theorems/99a21729-a417-5ec3-b5e7-e98f7e2b27f0
-- title:
--   Cartan Unit: mul star eq one of cartan
-- statement:
--   The Cartan Unit construction uses the mul star eq one of cartan property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabilizerEigenvectorIdeleAbsolute.lean#L24-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabilizerEigenvectorIdeleAbsolute.lean#L24-L36

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_82.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativelyCompactStabilizer
import Definitions.hex_60.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerEigenvectorIdeleAbsolute
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.CartanUnit
variable {n : ℕ}

theorem GlobalTheory.ThK.CartanUnit.mul_star_eq_one_of_cartan {M θ k : Matrix (Fin n) (Fin n) ℂ} (hC : IsCartan M θ) (hk : kᵀ * M * k.map star = M)
    (hc : Commute k θ) {x : Fin n → ℂ} (hx : x ≠ 0) {c : ℂ} (hkx : k *ᵥ x = c • x) : c * star c = 1 := by sorry
