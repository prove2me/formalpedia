-- Prove2me | Theorems.hex_92.hex_7b.Thm_GlobalTheory_LeviRatSkew_levi_core
-- name    : GlobalTheory.LeviRatSkew.levi_core
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:46:44.185271+00:00
-- url     : https://prove2.me/theorems/927b1f45-6c0c-5a53-a7e5-2e6c60da6c64
-- title:
--   Levi Rat Skew: levi core
-- statement:
--   The Levi Rat Skew construction uses the levi core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicPlaneRestrictedSkew.lean#L19-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicPlaneRestrictedSkew.lean#L19-L74

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_5e.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicPlaneRestrictedSkew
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LeviRatSkew
open Matrix
variable {R : Type} [CommRing R]

theorem GlobalTheory.LeviRatSkew.levi_core (s : R →+* R) {n n₁ : ℕ} (J : Matrix (Fin n) (Fin n) R) (J₁ : Matrix (Fin n₁) (Fin n₁) R)
    (ι : Matrix (Fin n) (Fin n₁) R) (Q : Matrix (Fin n₁) (Fin n) R) (hQι : Q * ι = 1)
    (h1 : J * ι.map s = Qᵀ * J₁) (h2 : ιᵀ * J = J₁ * Q.map s) (hg1 : ιᵀ * J * ι.map s = J₁)
    (g : GL (Fin n₁) R) (hg : (g : Matrix (Fin n₁) (Fin n₁) R)ᵀ * J₁ * (g : Matrix (Fin n₁) (Fin n₁) R).map s = J₁) :
    ∃ m : GL (Fin n) R, (m : Matrix _ _ R)ᵀ * J * (m : Matrix _ _ R).map s = J ∧
      (m : Matrix _ _ R) * ι = ι * (g : Matrix (Fin n₁) (Fin n₁) R) ∧
      ∀ v, Q *ᵥ v = 0 → (m : Matrix _ _ R) *ᵥ v = v := by sorry
