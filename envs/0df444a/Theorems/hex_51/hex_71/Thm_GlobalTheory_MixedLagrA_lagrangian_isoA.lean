-- Prove2me | Theorems.hex_51.hex_71.Thm_GlobalTheory_MixedLagrA_lagrangian_isoA
-- name    : GlobalTheory.MixedLagrA.lagrangian_isoA
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:23:34.333437+00:00
-- url     : https://prove2.me/theorems/5171c558-a994-5bf0-8018-52cc8a8dd1dc
-- title:
--   Mixed Lagr A: lagrangian iso A
-- statement:
--   The Mixed Lagr A construction uses the lagrangian iso A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigATripleSeesaw.lean#L223-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigATripleSeesaw.lean#L223-L272

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_40.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneRestrictionIsPair
import Definitions.hex_8c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticIsotropicPlaneVanishesAdelicStatement
import Definitions.hex_12.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticIsotropicEmbeddedVanishesAdelicStatement
import Definitions.hex_62.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticFormRestrictedPlaneStatement
import Definitions.hex_c3.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewDeterminantNeZeroFirstSpaceStatement
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPairOfIsTriple
import Definitions.hex_b3.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigATripleSeesaw
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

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
open GlobalTheory GlobalTheory.MixedLagrA
open Matrix GlobalTheory.MixedLagrX

theorem GlobalTheory.MixedLagrA.lagrangian_isoA : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ) (G : Geo σ (b + 2) a') (G₁ : Geo σ b a')
    (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' →
    ∀ (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (om₁ : Rep σ G₁.V G₁.W) (om₁' : Rep σ G₁.V' G₁.W), IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∃ L : Submodule F ((Fin (b + 2) × Fin (b + 2 + a') → F) × (Fin (b + 2) × Fin (b + 2 + a') → F)), (∀ p ∈ L, ∀ q ∈ L, p.1 ⬝ᵥ q.2 = q.1 ⬝ᵥ p.2) ∧
      Module.finrank F L = Fintype.card (Fin (b + 2) × Fin (b + 2 + a')) ∧
      ∀ (t : AF F), ∀ w ∈ L, ∃ u₁ ∈ iso0 (F := F) (b + 2) H', ∃ u₂ ∈ {u : Matrix (Fin (b + 2)) (Fin (b + 2 + a')) (AE F E) | ∃ y, u = Matrix.vecMulVec (incV F H.x) (incM F H'.ι *ᵥ y)},
        ∃ z : Matrix (Fin b) (Fin (b + a')) (AE F E), (G₁.M.co.e z).1 = 0 ∧ ∀ φ : Fn F (b + 2) (b + 2 + a'),
          schr B.ψ (t • ((fun i => algebraMap F (AF F) (w.1 i)), (fun i => algebraMap F (AF F) (w.2 i)))) φ =
            G.M.co.rho B.ψ u₁ (G.M.co.rho B.ψ u₂ (G.M.co.rho B.ψ (incM F H.ι * z * (incM F H'.ι)ᵀ) φ)) := by sorry
