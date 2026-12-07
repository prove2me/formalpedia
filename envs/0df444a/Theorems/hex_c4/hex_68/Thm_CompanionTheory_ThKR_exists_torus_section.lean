-- Prove2me | Theorems.hex_c4.hex_68.Thm_CompanionTheory_ThKR_exists_torus_section
-- name    : CompanionTheory.ThKR.exists_torus_section
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:38:08.631531+00:00
-- url     : https://prove2.me/theorems/c4689056-48ba-588b-afa1-cb0959925f42
-- title:
--   Th KR: exists torus section
-- statement:
--   The Th KR construction uses the exists torus section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/ThickeningEstimates/LieGroupReduction/SiegelAbs.lean#L275-L335
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/ThickeningEstimates/LieGroupReduction/SiegelAbs.lean#L275-L335

import Definitions.hex_47.hex_8e.Def_CompanionTheory_ThickeningEstimates_LieGroupReduction_SiegelCore
import Definitions.hex_e8.hex_d7.Def_CompanionTheory_ThickeningEstimates_SiegelDomainEstimates_LeHeightOfIsTorusElt
import Definitions.hex_aa.hex_bc.Def_CompanionTheory_ThickeningEstimates_LieGroupReduction_SiegelAbs
import Theorems.hex_a0.hex_aa.Thm_CompanionTheory_ThKEst_Sieg_rId_add
import Theorems.hex_51.hex_de.Thm_CompanionTheory_ThKEst_Sieg_rId_inf
import Theorems.hex_79.hex_de.Thm_CompanionTheory_ThKEst_Sieg_rId_snd
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_4e.hex_56.Thm_P2M_CompanionTheory_ThKEst_Sieg_rId_zero__95fadfe44b40

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.AdelicU GlobalTheory.SiegelSet
open Formalism.UG (cT)
open CompanionTheory.ThKEst (rId)
open CompanionTheory.ThKEst.Sieg (rId_add rId_zero' rId_snd rId_inf)
open CompanionTheory CompanionTheory.ThKR
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n r : ℕ} {J : Matrix (Fin n) (Fin n) E} {X Y : Matrix (Fin n) (Fin r) E}

theorem CompanionTheory.ThKR.exists_torus_section (h : IsCMExt F E σ) (hJ : IsHermND σ J) (hW : IsWittFrame σ J X Y) (P : Subgroup (GAd σ J))
    (hP : ∀ p, p ∈ P ↔ p ∈ minPar σ J X) {a : (Fin r → ℝ) → GAd σ J} (hadd : ∀ s t, a (s + t) = a s * a t)
    (honX : ∀ t, (matHom _ σ J (a t)).1 * GlobalTheory.SiegelSet.adMat F X =
      GlobalTheory.SiegelSet.adMat F X * Matrix.diagonal (fun i => algebraMap (AF F) (AF F ⊗[F] E) (rId F (t i))))
    (ta : (Fin r → ℝ) → P) (hta : ∀ t, (ta t : GAd σ J) = a t) :
    ∃ τ : P → Fin r → ℝ, Continuous τ ∧ (∀ p q, τ (p * q) = τ p + τ q) ∧ (∀ t, τ (ta t) = t) ∧
      (∀ p (hp : p ∈ minParOne σ J X), τ ⟨p, (hP p).2 (minParOne_sub hp)⟩ = 0) ∧
      ∀ p : P, p.1 * (a (τ p))⁻¹ ∈ minParOne σ J X := by sorry
