-- Prove2me | Theorems.hex_87.hex_22.Thm_UpperTheory_thetaLift_pure_tensor_of_isFinF
-- name    : UpperTheory.thetaLift_pure_tensor_of_isFinF
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T01:12:33.033044+00:00
-- url     : https://prove2.me/theorems/872279f6-5a62-5a2c-9602-e63df8e806c5
-- title:
--   Upper Theory: theta Lift pure tensor of is Fin F
-- statement:
--   The Upper Theory construction uses the theta Lift pure tensor of is Fin F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ThetaLiftPureTensorOfIsFinF.lean#L147-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ThetaLiftPureTensorOfIsFinF.lean#L147-L171

import Mathlib
import Definitions.hex_b7.hex_bd.Def_Development_AutomorphicArithmetic_LocalEmbeddings_StageGeoDefs
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bc.hex_6d.Def_Development_AutomorphicArithmetic_DivisorFrames_ThetaTransformFockModelEqOfStandardChar
import Definitions.hex_ef.hex_48.Def_Development_AutomorphicArithmetic_DivisorFrames_ThetaOperatorIntertwinesHeisenberg
import Definitions.hex_a8.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilModelArchimedeanExponent
import Definitions.hex_5c.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaussianDatumFlippedFiniteTensorBigRoute
import Definitions.hex_53.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdmissibleCMBaseDataOfSquareTupleStanding
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_3c.hex_3c.Def_Development_AutomorphicArithmetic_DivisorFrames_ThetaLiftPureTensorOfIsFinF
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints GlobalTheory.Grid GlobalTheory.ChainFr GlobalTheory.SquareComm GlobalTheory.FinMatch
open scoped TensorProduct ComplexConjugate GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Classical
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Geo piW chrW unifAt latAtV At SInf)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.TripleRead (thO ptO)
open GlobalTheory.AdelicU (evFin splitPrime IsSplitBasis)
open GlobalTheory.BotMatch (evW)
open GlobalTheory.StageGeo
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem UpperTheory.thetaLift_pure_tensor_of_isFinF :
    ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (ε : Bool) (S X : HSp D) (d : ℕ) (hd : d = X.rank)
        (Bs : Base D.host.F D.host.E) (Vs : Spc D.host.F D.host.E S.rank) (Ws : Spc D.host.F D.host.E d)
        (M : Model D.sp.cm.sig Vs Ws), IsPair ψ ε S X (finCongr hd) Bs Vs Ws M → ∀ (θ : InfFam D), IsInfFam θ →
        ∀ (A : Fr S) (B : Fr X), IsCart ε A B (finCongr hd) Bs Vs Ws →
        ∀ (g : SInf D.host.F (Fin S.rank × Fin d)), g ≠ 0 →
        ∀ (φ₀ : ∀ v : HeightOneSpectrum (𝓞 D.host.F), (Fin S.rank × Fin d → Fv D.host.F v) → ℂ), (∀ v, φ₀ v ∈ GlobalTheory.WeilM.SB _) →
        (∀ᶠ v in Filter.cofinite, φ₀ v = M.vac v) → (∀ v, φ₀ v ≠ 0) →
        IsFinF ψ θ ε A B (thO M ψ (sgn ε S).gram (finCongr hd) (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure g φ₀)) →
        ∃ Φ : PolF D X.rank S.rank →ₗ[ℂ] SInf D.host.F (Fin S.rank × Fin d), LinearMap.range Φ = M.Pol Bs.ψ Bs.emb ∧
          ∀ (φ : ∀ v : HeightOneSpectrum (𝓞 D.host.F), (Fin S.rank × Fin d → Fv D.host.F v) → ℂ), (∀ v, φ v ∈ GlobalTheory.WeilM.SB _) →
            (∀ᶠ v in Filter.cofinite, φ v = M.vac v) → ∀ P,
            thO M ψ (sgn ε S).gram (finCongr hd) (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure (Φ P) φ) =
              fockF ψ θ ε A B (thO M ψ (sgn ε S).gram (finCongr hd) (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure g φ)) P := by sorry
