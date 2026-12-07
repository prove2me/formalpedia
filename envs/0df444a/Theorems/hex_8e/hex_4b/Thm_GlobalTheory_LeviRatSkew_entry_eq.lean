-- Prove2me | Theorems.hex_8e.hex_4b.Thm_GlobalTheory_LeviRatSkew_entry_eq
-- name    : GlobalTheory.LeviRatSkew.entry_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:42:12.284815+00:00
-- url     : https://prove2.me/theorems/8e4b8608-8c2b-5c39-b3d8-06816fad2b4c
-- title:
--   Levi Rat Skew: entry eq
-- statement:
--   The Levi Rat Skew construction uses the entry eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicPlaneRestrictedSkew.lean#L107-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicPlaneRestrictedSkew.lean#L107-L114

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_5e.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicPlaneRestrictedSkew
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_68.hex_5c.Thm_GlobalTheory_PointAtPlaceHom_entry_eq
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LeviRatSkew
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.LeviRatSkew.entry_eq (σ : E →ₐ[F] E) (hσ : ∀ x, σ (σ x) = x) {n n₁ : ℕ} (J : Matrix (Fin n) (Fin n) E) (ι : Matrix (Fin n) (Fin n₁) E)
    (hskew : ∀ i j, σ (J j i) = -J i j) (z : Fin n → E) (k : Fin n₁) :
    (((ι.map σ)ᵀ * Jᵀ) *ᵥ z) k = -σ (form σ J (fun i => ι i k) z) := by sorry
