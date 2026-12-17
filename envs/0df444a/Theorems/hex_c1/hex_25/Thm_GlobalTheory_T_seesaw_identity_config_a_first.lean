-- Prove2me | Theorems.hex_c1.hex_25.Thm_GlobalTheory_T_seesaw_identity_config_a_first
-- name    : GlobalTheory.T.seesaw_identity_config_a_first
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:26:17.74552+00:00
-- url     : https://prove2.me/theorems/c125f6ef-2261-52a1-9e1e-0018d72028f5
-- title:
--   T: seesaw identity config a first
-- statement:
--   The T construction uses the seesaw identity config a first property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawIdentityConfigAFirstStatement.lean#L22-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawIdentityConfigAFirstStatement.lean#L22-L36

import Mathlib
import Definitions.hex_36.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawIdentityConfigAFirst
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocFieldFv
import Definitions.hex_df.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedLocalInducedSpaceIsoStatement
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_4b.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryMatrixSurjectiveStatement
import Definitions.hex_34.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceCharacterComponentSmoothUnitaryConductStatement
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_e6.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawIdentityConfigAFirstStatement
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.IndLineGL
open scoped GlobalTheory.IndLineGL
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.seesaw_identity_config_a_first : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (b a' : ℕ) (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b)
    (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' →
    ∀ (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (om₁ : Rep σ G₁.V G₁.W) (om₁' : Rep σ G₁.V' G₁.W),
      IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' → ∀ (v : Pl F) (t : E →ₐ[F] Fv F v),
      ∃ (c : GL (Fin (b + 2 + a')) (Fv F v)) (e : (Σ i : Fin 3, Fin (blk3 (b + a') i)) ≃ Fin (b + 2 + a'))
        (ξ₁ ξ₂ : (Fv F v)ˣ →* ℂˣ),
        (∀ h ∈ UAt σ G.W (evFin F v), GlobalTheory.KSplit.locMat t c h ∈ unipRad (Fv F v) e → h ∈ unip σ G.W H') ∧
        ∀ (l : Levi (Fv F v) (fun i : Fin 3 => Fin (blk3 (b + a') i))), ∀ h ∈ UAt σ G.W (evFin F v),
          GlobalTheory.KSplit.locMat t c h = leviEmb (Fv F v) e l →
          ∃ (s : (AE F E)ˣ) (h₁ : UA σ G₁.W.J), IsLevi H' s h₁ h ∧ h₁ ∈ UAt σ G₁.W (evFin F v) ∧
            GlobalTheory.KSplit.locMat t (1 : GL (Fin (b + a')) (Fv F v)) h₁ = l 1 ∧
            (X.α s : ℂ) * (((absE F E s : ℝ) ^ ((a' : ℝ) / 2) : ℝ) : ℂ) =
              ((ξ₁ (Matrix.GeneralLinearGroup.det (l 0)) * ξ₂ (Matrix.GeneralLinearGroup.det (l 2)) : ℂˣ) : ℂ) := by sorry
