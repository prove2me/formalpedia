-- Prove2me | Theorems.hex_a0.hex_12.Thm_UpperTheory_vectorValued_autForm_equivariant_infinite_component
-- name    : UpperTheory.vectorValued_autForm_equivariant_infinite_component
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T11:57:23.719034+00:00
-- url     : https://prove2.me/theorems/a0124de6-0783-501d-a860-933b33749180
-- title:
--   Upper Theory: vector Valued aut Form equivariant infinite component
-- statement:
--   The Upper Theory construction uses the vector Valued aut Form equivariant infinite component property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/VectorValuedAutFormEquivariantInfiniteComponent.lean#L60-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/VectorValuedAutFormEquivariantInfiniteComponent.lean#L60-L113

import Mathlib
import Definitions.hex_d7.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSystemOf
import Definitions.hex_cc.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStableComplBot
import Definitions.hex_1e.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitAtOfIsSplitPl
import Definitions.hex_44.hex_51.Def_Development_AutomorphicArithmetic_DivisorFrames_VectorValuedAutFormEquivariantInfiniteComponent
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR GlobalTheory.UnitaryBC GlobalTheory.FrameAut Formalism.CohomologicalDescent.DepthNonnegative
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem UpperTheory.vectorValued_autForm_equivariant_infinite_component :
    ∀ (D : D7) [IsCMField D.host.E] (V : HSp D) (θ : D.what₂.Tau → (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ))
        (j : UA D.host.E V.rank ≃ₜ* GA D V) (h₀ : GA D V), IsInfFam θ → GlobalTheory.DefTransfer.IsTransfer V θ j h₀ →
        ∀ (emb : D.what₂.Tau → (D.host.E →+* ℂ)), (∀ τ, emb τ = tauE D τ ∨ emb τ = ComplexEmbedding.conjugate (tauE D τ)) →
        ∀ (mu : D.what₂.Tau → ℕ → ℕ) (sh : D.what₂.Tau → ℤ) (Fm : Bridge.Gf V → NablaT ℂ V.rank mu), Fm ≠ 0 →
        (∀ (γ : GQ V) (γ₀ : GL (Fin V.rank) D.host.E), matHom V γ = Matrix.GeneralLinearGroup.map (incA D) γ₀ → ∀ g,
          Fm (Bridge.ratF V γ * g) = wtOp ℂ V.rank mu sh (fun τ => Matrix.GeneralLinearGroup.map (emb τ) γ₀) (Fm g)) →
        (∀ᶠ κ in nhds (1 : GA D V), ∀ g, Fm (g * (finHom V).rangeRestrict κ) = Fm g) →
        ∃ F1 : UA D.host.E V.rank → NablaT ℂ V.rank mu, F1 ≠ 0 ∧
          (∀ γ ∈ ratU D.host.E V.rank, ∀ g, F1 (γ * g) = wtOp ℂ V.rank mu sh (fun τ => cEmb (emb τ) γ) (F1 g)) ∧
          (∀ x ∈ infU D.host.E V.rank, ∀ g, F1 (g * x) = F1 g) ∧ (∀ᶠ y in nhds (1 : UA D.host.E V.rank), ∀ g, F1 (g * y) = F1 g) ∧
          ∃ A : Module.End ℂ (NablaT ℂ V.rank mu), ∀ x, F1 x = A (Fm ((finHom V).rangeRestrict (j x * h₀))) := by sorry
