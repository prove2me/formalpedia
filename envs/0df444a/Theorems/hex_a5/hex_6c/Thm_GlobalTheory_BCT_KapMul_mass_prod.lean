-- Prove2me | Theorems.hex_a5.hex_6c.Thm_GlobalTheory_BCT_KapMul_mass_prod
-- name    : GlobalTheory.BCT.KapMul.mass_prod
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:19:04.563582+00:00
-- url     : https://prove2.me/theorems/a56c96b4-0575-53ae-86c9-57f8b1a51507
-- title:
--   Kap Mul: mass prod
-- statement:
--   The Kap Mul construction uses the mass prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KappaConstantMulOfCoprimeEllipticPolynomials.lean#L90-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KappaConstantMulOfCoprimeEllipticPolynomials.lean#L90-L117

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_64.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedCentralizerIsNormOneTorus
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_4a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaConstantMulOfCoprimeEllipticPolynomials
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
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
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.KapMul
open Topology
variable {G₁ G₂ G : Type} [Group G₁] [Group G₂] [Group G] [TopologicalSpace G₁] [TopologicalSpace G₂]
  [TopologicalSpace G]

theorem GlobalTheory.BCT.KapMul.mass_prod [T2Space G₁] [T2Space G₂] (ι : G₁ × G₂ →* G) (hι : IsClosedEmbedding ι) (θ₁ : G₁ →* G₁)
    (θ₂ : G₂ →* G₂) (θ : G →* G) (Γ₁ : Subgroup G₁) (Γ₂ : Subgroup G₂) (Γ : Subgroup G) (δ₁ : G₁) (δ₂ : G₂) (δ : G)
    (hT : twCent θ δ = ((twCent θ₁ δ₁).prod (twCent θ₂ δ₂)).map ι)
    (hΓ : ∀ x y, ι (x, y) ∈ Γ ↔ x ∈ Γ₁ ∧ y ∈ Γ₂) : mass θ Γ δ = mass θ₁ Γ₁ δ₁ * mass θ₂ Γ₂ δ₂ := by sorry
