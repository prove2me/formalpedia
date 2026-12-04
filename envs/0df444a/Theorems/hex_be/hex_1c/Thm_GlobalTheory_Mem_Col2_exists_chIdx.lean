-- Prove2me | Theorems.hex_be.hex_1c.Thm_GlobalTheory_Mem_Col2_exists_chIdx
-- name    : GlobalTheory.Mem.Col2.exists_chIdx
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:55:41.744895+00:00
-- url     : https://prove2.me/theorems/be1cc98c-20ac-5a90-b9ae-07c3c0d50052
-- title:
--   Col2: exists ch Idx
-- statement:
--   The Col2 construction uses the exists ch Idx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NotMemVGsOfMemQE.lean#L613-L636
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NotMemVGsOfMemQE.lean#L613-L636

import Mathlib
import Definitions.hex_8c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_52.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsNormalFormLattice
import Definitions.hex_42.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeNormalFormCoordinates
import Definitions.hex_91.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeightedBoxSumAtPrimeEqOfBoundedSchwartz
import Definitions.hex_e6.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnfoldingBoundedIntegral
import Definitions.hex_78.hex_32.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnipotentRadicalsActAffineUnfoldingSpaces
import Definitions.hex_e7.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnfoldingAffineSpaceMemIffIntrinsic
import Definitions.hex_38.hex_be.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ParahoricLeIntegralGl
import Definitions.hex_8b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsNormEqOfSplitFactor
import Definitions.hex_bb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiMapsAndOmegaLaw
import Definitions.hex_0a.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleRepresentativesFiniteLevelCosetsStatement
import Definitions.hex_4d.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeNormalFormModuloUnipotentSemidirectStatement
import Definitions.hex_aa.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasLatticeNormalFormOfBetweenStatement
import Definitions.hex_51.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowTypeMulOnLevelAtTwistPrimeStatement
import Definitions.hex_1e.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowTypeMulOnSymmetricLevelAtTypePrimeStatement
import Definitions.hex_46.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowTypeOneAddPrimeSmulEqOneStatement
import Definitions.hex_85.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepDatumBoundedAtTypePrimeStatement
import Definitions.hex_ed.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AffineEigenvalueEqOneOfBoxSumNeZeroStatement
import Definitions.hex_a9.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnfoldingCharArgMulLeftUnipotentStatement
import Definitions.hex_d7.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormOneDetEqOneStatement
import Definitions.hex_de.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelGroupModTypePrimeStatement
import Definitions.hex_53.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelGroupReductionStepZeroTypePrimeStatement
import Definitions.hex_db.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelCharacterStepZeroTypePrimeStatement
import Definitions.hex_0b.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelStepZeroAtTwistPrimeFullStatement
import Definitions.hex_15.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProjConjLevelLeIntegralGLAtTypePrimeStatement
import Definitions.hex_3c.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeNormalFormViaMatrixStatement
import Definitions.hex_09.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotMemVGsOfMemQE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV

theorem GlobalTheory.Mem.Col2.exists_chIdx {X : Fields} {Pr : Primes X} {R : Ranks} (hX : X.Ok) (hPr : Pr.Ok) (Ch : Chars X Pr R.m)
    (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (hsel : IsSel X sel) {S : Set ℕ} (hS : ∀ i, Pr.g i ∈ S)
    (mu : Tup X.F X.E X.K S) (G : ChGlob X R.m) (e : Fin R.m → X.Tau → ℚ) (he : ∀ j τ, ∃ z : ℤ, e j τ = z)
    (eta : Formalism.L2.Host.HChar X.E) (hT : Ch.Tied G.σ₀ e G.mu0 eta)
    (hW : Ch.WeilTied G.σ₀ G.xi0) (hxi : XiUnitAt (rowSG Pr sel mu) G.xi0)
    (M A B Dq : ℕ) (hM : R.m ≤ M) (hA : M ≤ A) (hB : M ≤ B) (hD : 2 * M ≤ Dq)
    (hsq : ∀ P : rowSG Pr sel mu, ∃ s : X.K, s ^ 2 = (qOf P.1 : X.K))
    (hroot : ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → ∃ ζ : X.K, IsPrimitiveRoot ζ (qOf P.1 ^ Dq)) :
    ∃ (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))),
      cst.sharp = true ∧ cst.M = M ∧ cst.A = A ∧ cst.B = B ∧ (∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → cst.D P = Dq) ∧
      L.Ok Ch sel mu cst G (R.m - 2) ∧
      (∀ j (b : L.β j) (P : rowSG Pr sel mu), P.1 ∉ Pr.vGs → GlobalTheory.IndefiniteRowSideFullHecke.SandwichNormalForm.NF Pr j P.1 (L.h j b P)) ∧
      ∀ j (b : L.β j) (P : rowSG Pr sel mu), P.1 ∉ Pr.vGs →
        ∃ (nn : Fin (cOf R j) → ℤ) (z : Fin (R.N j) → X.E), (∀ i, -(j : ℤ) ≤ nn i ∧ nn i ≤ 0) ∧
          (fun l : Fin (R.N j + cOf R j) => if hl : l.1 < R.N j then z ⟨l.1, hl⟩ else 0) ∈ lamYat (Pr := Pr) (R := R) j P.1 ∧
          (lamYat (Pr := Pr) (R := R) j P.1).map ((L.h j b P).toLinearMap.restrictScalars (𝓞 X.E)) =
            (lamYat (Pr := Pr) (R := R) j P.1).map
              ((Matrix.toLin' (IdxEx.nfMat (R.N j) (cOf R j) (qOf P.1 : X.E) nn z)).restrictScalars (𝓞 X.E)) := by sorry
