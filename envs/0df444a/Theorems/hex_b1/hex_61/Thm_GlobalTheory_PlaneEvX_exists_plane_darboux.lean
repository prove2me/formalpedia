-- Prove2me | Theorems.hex_b1.hex_61.Thm_GlobalTheory_PlaneEvX_exists_plane_darboux
-- name    : GlobalTheory.PlaneEvX.exists_plane_darboux
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T01:53:34.934797+00:00
-- url     : https://prove2.me/theorems/b161d6af-03c0-5457-b2c2-7e809e30cbfa
-- title:
--   Plane Ev X: exists plane darboux
-- statement:
--   The Plane Ev X construction uses the exists plane darboux property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleHyperbolicPlaneSplit.lean#L218-L323
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleHyperbolicPlaneSplit.lean#L218-L323

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_2e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalDarbouxHermitianTensorAdeles
import Definitions.hex_48.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDotProductRepresentationCompactCharacterLo
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_99.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodSchrodingerModel
import Definitions.hex_89.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdaptedBasisHermitian
import Definitions.hex_e6.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinatesGoodModelStatement
import Definitions.hex_d0.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRestrictionExtendByZero
import Definitions.hex_9b.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendByZeroMemSchA
import Definitions.hex_df.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendByZeroSchwartzBruhatMap
import Definitions.hex_c0.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLatticeImageOpen
import Definitions.hex_0c.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeInvariantVectorLocalSupport
import Definitions.hex_a2.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumVectorIffLatticeEigen
import Definitions.hex_62.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCoordinateInjectionAdapted
import Definitions.hex_14.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCoordinateInjectionDarboux
import Definitions.hex_31.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleHyperbolicPlaneSplit
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2f.hex_ba.Thm_GlobalTheory_AmpleLocal_Sc_extend
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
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
open scoped GlobalTheory.VacAny
noncomputable section
open GlobalTheory GlobalTheory.PlaneEvX
open GlobalTheory.AdaptedDarboux

theorem GlobalTheory.PlaneEvX.exists_plane_darboux {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (n₁ d : ℕ) (J : Matrix (Fin (n₁ + 2)) (Fin (n₁ + 2)) E) (J₁ : Matrix (Fin n₁) (Fin n₁) E) (K : Matrix (Fin d) (Fin d) E)
    (x y : Fin (n₁ + 2) → E) (ι : Matrix (Fin (n₁ + 2)) (Fin n₁) E)
    (hσ : ∀ a, σ (σ a) = a) (h2' : Module.finrank F E = 2) (hJ : ∀ i j, σ (J j i) = J i j) (hK : ∀ i j, σ (K j i) = -K i j)
    (hJ₁ : J₁.det ≠ 0) (hK' : K.det ≠ 0) (hxx : form σ J x x = 0) (hyy : form σ J y y = 0) (hxy : form σ J x y = 1)
    (horth : ∀ u, form σ J (ι *ᵥ u) x = 0 ∧ form σ J (ι *ᵥ u) y = 0) (hgram : ιᵀ * J * ι.map σ = J₁)
    (co₁ : Darboux (symp (R := AF F) (cA σ) (-1) (incM F J₁) (incM F K)) (Fin n₁ × Fin d))
    (hrat : ∀ m : Matrix (Fin n₁) (Fin d) E, ∃ a b : Fin n₁ × Fin d → F,
      co₁.e (incM F m) = (fun i => algebraMap F (AF F) (a i), fun i => algebraMap F (AF F) (b i))) :
    ∃ (j : Fin n₁ × Fin d → Fin (n₁ + 2) × Fin d)
      (co : Darboux (symp (R := AF F) (cA σ) (-1) (incM F J) (incM F K)) (Fin (n₁ + 2) × Fin d)),
      Function.Injective j ∧
      (∀ m : Matrix (Fin (n₁ + 2)) (Fin d) E, ∃ a b : Fin (n₁ + 2) × Fin d → F,
        co.e (incM F m) = (fun i => algebraMap F (AF F) (a i), fun i => algebraMap F (AF F) (b i))) ∧
      (∀ z, co.e (incM F ι * z) = (Function.extend j (co₁.e z).1 0, Function.extend j (co₁.e z).2 0)) ∧
      (∀ z, (co.e (Matrix.vecMulVec (incV F x) z)).1 = 0 ∧ ∀ k, (co.e (Matrix.vecMulVec (incV F x) z)).2 (j k) = 0) ∧
      (∀ w, (co.e w).1 = 0 → (∀ k, (co.e w).2 (j k) = 0) → ∃ z, w = Matrix.vecMulVec (incV F x) z) := by sorry
