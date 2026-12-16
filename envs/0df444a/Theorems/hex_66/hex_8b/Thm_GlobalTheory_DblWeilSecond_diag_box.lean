-- Prove2me | Theorems.hex_66.hex_8b.Thm_GlobalTheory_DblWeilSecond_diag_box
-- name    : GlobalTheory.DblWeilSecond.diag_box
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:55:38.985865+00:00
-- url     : https://prove2.me/theorems/668b229d-9c71-59c2-8015-aa67c914e2a1
-- title:
--   Dbl Weil Second: diag box
-- statement:
--   The Dbl Weil Second construction uses the diag box property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopCMulBlk.lean#L41-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopCMulBlk.lean#L41-L118

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ba.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFamOfContinuousAt
import Definitions.hex_72.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxC
import Definitions.hex_e2.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledModelDarbouxWeilActionStatement
import Definitions.hex_bc.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledPairEmbeddingBlockDiagonalStatement
import Definitions.hex_30.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledPairDarbouxSeesawStatement
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_5e.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopCMulBlk
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_8d.hex_09.Thm_PI_VolStabS_IsAdmS_adm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory.Doubling GlobalTheory.ThK.DblKer
open GlobalTheory.DblDatum
noncomputable section
open GlobalTheory GlobalTheory.DblWeilSecond
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.DblWeilSecond.diag_box (σ : E →ₐ[F] E) (B : Base F E) (n d : ℕ) (Xs : Spc F E n) (W : Spc F E d) (M : Model σ Xs W)
    (χX χW : Chr F E) (om : Rep σ Xs W) (r s' r₁ s₁ : ℕ) (hP : IsPair B M χX χW om r s' r₁ s₁)
    (W₂ : Spc F E (d + d)) (hJ : W₂.J = dblGram finSumFinEquiv W.J)
    (i : UA σ W.J × UA σ W.J →* UA σ W₂.J) (hi : ∀ h h', mat (i (h, h')) = blkMat finSumFinEquiv (mat h) (mat h'))
    (co : Darboux (symp (R := AF F) (cA σ) (-1) (incM F Xs.J) (incM F W₂.J)) (Fin n × Fin (d + d)))
    (hrat : ∀ x : Matrix (Fin n) (Fin (d + d)) E, ∃ y z : Fin n × Fin (d + d) → F,
      co.e (incM F x) = (fun i => algebraMap F (AF F) (y i), fun i => algebraMap F (AF F) (z i)))
    (hΔ : ∀ u, (∀ i, u i ∈ diagSub (AE F E) finSumFinEquiv) → (co.e u).1 = 0)
    (hN : ∀ u, (∀ i, u i ∈ antiSub (AE F E) finSumFinEquiv) → (co.e u).2 = 0)
    (om₂ : Rep σ Xs W₂) (hom₂ : IsUWeilPair (cA σ) (adeleClass F) B.ψ (-1) (incM F Xs.J) (incM F W₂.J) co χX 1 om₂)
    (e : (((Fin n × Fin d ⊕ Fin n × Fin d) → AF F) → ℂ) →ₗ[ℂ] ((Fin n × Fin (d + d) → AF F) → ℂ))
    (he1 : Set.BijOn e (schA F (Fin n × Fin d ⊕ Fin n × Fin d) : Set _) (schA F (Fin n × Fin (d + d)) : Set _))
    (he2 : ∀ l ∈ (adeleClass F).adm (Fin n × Fin (d + d)), l ∘ₗ e ∈ (adeleClass F).adm (Fin n × Fin d ⊕ Fin n × Fin d))
    (he3 : ∀ u, ∀ Ψ ∈ schA F (Fin n × Fin d ⊕ Fin n × Fin d), e (schr B.ψ (dblE M.co u) Ψ) = co.rho B.ψ u (e Ψ))
    (h : UA σ W.J) (Φ₁ : Fn F n d) (hΦ₁ : Φ₁ ∈ schA F (Fin n × Fin d)) (Φ₂ : Fn F n d)
    (hΦ₂ : Φ₂ ∈ schA F (Fin n × Fin d)) :
    om₂ (1, i (h, h)) (e (boxC Φ₁ Φ₂)) =
      ((χX (Matrix.GeneralLinearGroup.det h.1) : Circle) : ℂ) • e (boxC (om (1, h) Φ₁) (om (1, h) Φ₂)) := by sorry
