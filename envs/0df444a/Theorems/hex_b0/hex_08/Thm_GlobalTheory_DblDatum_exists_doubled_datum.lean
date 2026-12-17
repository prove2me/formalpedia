-- Prove2me | Theorems.hex_b0.hex_08.Thm_GlobalTheory_DblDatum_exists_doubled_datum
-- name    : GlobalTheory.DblDatum.exists_doubled_datum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:16:31.830649+00:00
-- url     : https://prove2.me/theorems/b00852f9-2f48-5d45-98fd-a66cf1d8e421
-- title:
--   Dbl Datum: exists doubled datum
-- statement:
--   The Dbl Datum construction uses the exists doubled datum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingPolarizedDataIntegral.lean#L25-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingPolarizedDataIntegral.lean#L25-L83

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ba.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFamOfContinuousAt
import Definitions.hex_72.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxC
import Definitions.hex_bb.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingPairLatticeThetaStatement
import Definitions.hex_77.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingPairLatticeMeasureStatement
import Definitions.hex_94.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingPairLocalIntegralStatement
import Definitions.hex_1f.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingPairGlobalIntegralStatement
import Definitions.hex_88.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledDarbouxCoordinatesStatement
import Definitions.hex_c8.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicThetaDistributionSumProductFunction
import Definitions.hex_db.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjMemAdelicSchwartzSpaceNumberFieldOfMem
import Definitions.hex_35.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpaceStatement
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_1b.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftLeftInvariant
import Definitions.hex_27.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingPolarizedDataIntegral
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_11.hex_33.Thm_GlobalTheory_DoubleCosetComm_InDC_theta
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_0f.hex_fb.Thm_GlobalTheory_RatWeilOp_IsOp_theta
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
open GlobalTheory GlobalTheory.DblDatum

theorem GlobalTheory.DblDatum.exists_doubled_datum : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (n d : ℕ) (Xs : Spc F E n) (W : Spc F E d) (M : Model σ Xs W) (χX χW : Chr F E) (om : Rep σ Xs W) (r s' r₁ s₁ : ℕ),
    IsPair B M χX χW om r s' r₁ s₁ →
    ∀ Φ₁ ∈ PolData B M, ∀ Φ₂ ∈ PolData B M,
    ∀ W₂ : Spc F E (d + d), W₂.J = dblGram finSumFinEquiv W.J → W₂.L = sumLat finSumFinEquiv W.L W.L →
    (∀ w, W₂.θ w = blkMat finSumFinEquiv (W.θ w) (-W.θ w)) →
    ∀ i : UA σ W.J × UA σ W.J →* UA σ W₂.J, (∀ h h', mat (i (h, h')) = blkMat finSumFinEquiv (mat h) (mat h')) →
    ∀ co : Darboux (symp (R := AF F) (cA σ) (-1) (incM F Xs.J) (incM F W₂.J)) (Fin n × Fin (d + d)),
      (∀ x : Matrix (Fin n) (Fin (d + d)) E, ∃ y z : Fin n × Fin (d + d) → F,
        co.e (incM F x) = (fun i => algebraMap F (AF F) (y i), fun i => algebraMap F (AF F) (z i))) →
      (∀ u, (∀ i, u i ∈ diagSub (AE F E) finSumFinEquiv) → (co.e u).1 = 0) →
      (∀ u, (∀ i, u i ∈ antiSub (AE F E) finSumFinEquiv) → (co.e u).2 = 0) →
    ∀ om₂ : Rep σ Xs W₂, IsUWeilPair (cA σ) (adeleClass F) B.ψ (-1) (incM F Xs.J) (incM F W₂.J) co χX 1 om₂ →
    ∀ K₂ : Subgroup (UA σ W₂.J), IsStab B K₂ →
    ∃ Φ ∈ schA F (Fin n × Fin (d + d)),
      FiniteDimensional ℂ (Submodule.span ℂ {Ψ | ∃ k ∈ K₂, Ψ = om₂ (1, k) Φ}) ∧
      ∃ c : ℂ, c ≠ 0 ∧ ∀ x h h', theta om Φ₁ x h * starRingEnd ℂ (theta om Φ₂ x h') =
        c * (theta om₂ Φ x (i (h, h')) * chiInv χX h') := by sorry
