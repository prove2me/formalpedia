-- Prove2me | Theorems.hex_ab.hex_81.Thm_GlobalTheory_PairDblVac_mem_of_KD_diag_anti
-- name    : GlobalTheory.PairDblVac.mem_of_KD_diag_anti
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:36:22.253434+00:00
-- url     : https://prove2.me/theorems/ab81d654-eb13-552c-84e6-57682f94224a
-- title:
--   Pair Dbl Vac: mem of KD diag anti
-- statement:
--   The Pair Dbl Vac construction uses the mem of KD diag anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenEqOneOfDiag.lean#L372-L384
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenEqOneOfDiag.lean#L372-L384

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_83.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledVacuumHeisenbergEigenDoubledLattice
import Definitions.hex_5d.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledStabilizerWeilOperatorTransportsLatticeEi
import Definitions.hex_03.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceDoubledEigenfunctionsLineVacuum
import Definitions.hex_eb.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledVacuumEigenInertPlaceLatticeStabiliser
import Definitions.hex_e8.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledVacuumEigenvalueEqOneInertPlace
import Definitions.hex_90.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBoxTensorLeftFixedLinearApply
import Definitions.hex_8c.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagOneNegOneConjAntidiagonalStabilizerMemStatement
import Definitions.hex_ec.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenEqOneOfDiag
import Theorems.hex_75.hex_f0.Thm_GlobalTheory_DblGenV_KD_inv
import Theorems.hex_b7.hex_b8.Thm_GlobalTheory_DblGenV_KD_mul
import Theorems.hex_4a.hex_26.Thm_GlobalTheory_DblGenV_PDiag_inv
import Theorems.hex_a3.hex_7f.Thm_GlobalTheory_DblGenV_mem_of_KD_diag_anti
import Theorems.hex_69.hex_26.Thm_GlobalTheory_DblVacEigen_doubled_vac_eigen
import Theorems.hex_9c.hex_f2.Thm_GlobalTheory_DblVacFactor_KD_inv
import Theorems.hex_ff.hex_6e.Thm_GlobalTheory_DblVacFactor_KD_mul
import Theorems.hex_23.hex_e8.Thm_GlobalTheory_DblVacSiegelV_eigen_eq_one_of_diag
import Theorems.hex_0f.hex_90.Thm_GlobalTheory_DblVacSiegel_eigen_eq_one_of_diag
import Theorems.hex_b3.hex_59.Thm_GlobalTheory_DblVacTransport_cols_mem
import Theorems.hex_49.hex_f1.Thm_P2M_GlobalTheory_VDblEig_boxFun_mem_SB__3f5494a45d97
import Theorems.hex_04.hex_02.Thm_P2M_GlobalTheory_VDblEig_star_mem_SB__41a13bbf2544
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc GlobalTheory.ThK
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.PairDblVac
open GlobalTheory.DblVacEigen hiding doubled_vac_eigen
open GlobalTheory.DblVacTransport (cols_mem)
open GlobalTheory.VDblEig (boxFun_mem_SB' star_mem_SB')
open GlobalTheory.DblVacSiegel hiding eigen_eq_one_of_diag
open GlobalTheory.DblGenV (KD_mul KD_inv PDiag_inv)

theorem GlobalTheory.PairDblVac.mem_of_KD_diag_anti : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (n d : ℕ) (X : Spc F E n) (W : Spc F E d) (M : Model σ X W) (χX χW : Chr F E) (om : Rep σ X W) (r₀ s₀ r₁ s₁ : ℕ),
    IsPair B M χX χW om r₀ s₀ r₁ s₁ →
    ∀ (v : Pl F) (w : HeightOneSpectrum (𝓞 E)), Formalism.UG.IsInertAt F E v w → UnrAt χW w → ∀ H : Subgroup (GlobalTheory.DblVac.UD σ X),
      (∀ p ∈ GlobalTheory.DblVac.KD σ X v, p ∈ GlobalTheory.DblVac.PDiag σ X → p ∈ H) →
      (∀ p ∈ GlobalTheory.DblVac.KD σ X v, p ∈ GlobalTheory.DblVac.PAnti σ X → p ∈ H) → ∀ g ∈ GlobalTheory.DblVac.KD σ X v, g ∈ H := by sorry
