-- Prove2me | Theorems.hex_d7.hex_cb.Thm_GlobalTheory_DblDatum_datum
-- name    : GlobalTheory.DblDatum.datum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-14T05:59:32.652938+00:00
-- url     : https://prove2.me/theorems/d7cb394a-c73a-5e45-915a-8bacabda71ef
-- title:
--   Dbl Datum: datum
-- statement:
--   The Dbl Datum construction uses the datum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingSeesawPolynomialData.lean#L57-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingSeesawPolynomialData.lean#L57-L93

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ae.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspW
import Definitions.hex_3f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegFamConst
import Definitions.hex_84.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelEisensteinDoubled_03f092312831c73b
import Definitions.hex_25.hex_34.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelWeilAnisotropicHermitian_e6c9af4f652c6ec5
import Definitions.hex_92.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLatticeCartanInvolutionStatement
import Definitions.hex_fe.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinatesDoubledSpaceStatement
import Definitions.hex_ca.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingDarbouxPairSettingStatement
import Definitions.hex_ff.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxSymplecticDoubledHermitianStatement
import Definitions.hex_dd.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingPolarizedDataIntegralStatement
import Definitions.hex_5d.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicOfDefinite
import Definitions.hex_9b.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicFundamentalDomainHaarSecond
import Definitions.hex_68.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicUnitaryIntegralConverges
import Definitions.hex_ae.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainLineDerivativeIntegral
import Definitions.hex_0b.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardTraceAddCharIsStandardCharOfAdmissibleCM
import Definitions.hex_55.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingSeesawPolynomialData
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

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
open GlobalTheory.Doubling
noncomputable section

theorem GlobalTheory.DblDatum.datum : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n d : ℕ) (Xs : Spc F E n) (W : Spc F E d) (M : Model σ Xs W) (χX χW : Chr F E) (om : Rep σ Xs W) (r s' r₁ s₁ : ℕ),
    IsPair B M χX χW om r s' r₁ s₁ → min r s' = 0 → 1 ≤ n → 1 ≤ d →
    ∀ Φ₂' ∈ PolData B M, ∀ Ψ' ∈ PolData B M,
    ∀ W₂ : Spc F E (d + d), W₂.J = dblGram finSumFinEquiv W.J → W₂.L = sumLat finSumFinEquiv W.L W.L →
    (∀ w, W₂.θ w = blkMat finSumFinEquiv (W.θ w) (-W.θ w)) →
    ∀ i : UA σ W.J × UA σ W.J →* UA σ W₂.J, (∀ h h', mat (i (h, h')) = blkMat finSumFinEquiv (mat h) (mat h')) →
    ∃ (K : Subgroup (UA σ W₂.J)) (φ₀ Ψ : UA σ W₂.J → ℂ) (κ : ℂ),
      IsStab B K ∧ IwasawaOf finSumFinEquiv (UG (cA σ) (incM F W₂.J)).subtype (absE F E) K ∧
      φ₀ ∈ degPSOf finSumFinEquiv (UG (cA σ) (incM F W₂.J)).subtype (absE F E) K χX (((n : ℂ) - (d : ℂ)) / 2) ∧
      (∀ s : ℂ, (d : ℝ) / 2 < s.re →
        GlobalTheory.AutomorphicL2Unitary.LeftInv ((siegelOf finSumFinEquiv (UG (cA σ) (incM F W₂.J)).subtype) ⊓ ratU σ W₂.J) (flatOf finSumFinEquiv (UG (cA σ) (incM F W₂.J)).subtype (absE F E) K φ₀ (((n : ℂ) - (d : ℂ)) / 2) s) ∧
        ∀ g, GlobalTheory.Eis.CosetConv (siegelOf finSumFinEquiv (UG (cA σ) (incM F W₂.J)).subtype) (ratU σ W₂.J) (flatOf finSumFinEquiv (UG (cA σ) (incM F W₂.J)).subtype (absE F E) K φ₀ (((n : ℂ) - (d : ℂ)) / 2) s) g) ∧
      (∀ g, GlobalTheory.Cont.HolValueAt (fun s => GlobalTheory.Eis.cosetSum (siegelOf finSumFinEquiv (UG (cA σ) (incM F W₂.J)).subtype) (ratU σ W₂.J) (flatOf finSumFinEquiv (UG (cA σ) (incM F W₂.J)).subtype (absE F E) K φ₀ (((n : ℂ) - (d : ℂ)) / 2) s) g) (((n : ℂ) - (d : ℂ)) / 2) (Ψ g)) ∧
      κ ≠ 0 ∧ ∀ h h', GlobalTheory.ThKLiftCusp.kern M om Ψ' Φ₂' h h' = κ * (Ψ (i (h, h')) * (((χX (Matrix.GeneralLinearGroup.det h'.1))⁻¹ : Circle) : ℂ)) := by sorry
