-- Prove2me | Theorems.hex_4e.hex_f1.Thm_GlobalTheory_InertSign_core
-- name    : GlobalTheory.InertSign.core
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:09:45.141846+00:00
-- url     : https://prove2.me/theorems/4ef1bc20-b74d-5d11-b095-a08d2b557900
-- title:
--   Inert Sign: core
-- statement:
--   The Inert Sign construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/WeilRepresentationVacuumSignInertPlaces.lean#L126-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/WeilRepresentationVacuumSignInertPlaces.lean#L126-L236

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_93.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslationIntertwinerUnitary
import Definitions.hex_df.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLine
import Definitions.hex_2c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPeriodPairIdealCurveLattice
import Definitions.hex_e9.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTraceOneIntegerConjDiffPrimeToStatement
import Definitions.hex_6c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTripleConstantEqOneDistributiveStatement
import Definitions.hex_74.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTripleConstantEqNegOnePowStatement
import Definitions.hex_1c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelLatticesFormSelfDualTriplesStatement
import Definitions.hex_f5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaLatticeTriplesDistributiveStatement
import Definitions.hex_8e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTripleDataOfNeighbourTripleStatement
import Definitions.hex_24.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTripleDiagonalDataOfSelfDualNeighbourTripleStatement
import Definitions.hex_4a.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTransvectionVectorsNeighbourStatement
import Definitions.hex_fc.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryTransvectionMovesLatticeAtPrimeStatement
import Definitions.hex_24.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLocalComponentUnitaryMatrixStatement
import Definitions.hex_5e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TrivialAtPrimeAdelicGLSubgroupStatement
import Definitions.hex_0f.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardParitySignLengthOfEqStatement
import Definitions.hex_34.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaFunctionsAllLevelsClosureStatement
import Definitions.hex_e4.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilRepresentationThetaMovedLatticeStatement
import Definitions.hex_f4.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilRepresentationCommHeisenbergIntertwinerStatement
import Definitions.hex_2f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilRepresentationVacuumSignInertPlaces
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.InertSign
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.InertSign
variable {D : D7} {T : Tor D} {N N' n : ℕ} (Λ : Lat D n → AddSubgroup (VC D N N'))
  (ω : GA D n → (VC D N N' → ℂ) → (VC D N N' → ℂ)) (e0 : VC D N N' → ℂ) (σ : ℂ)

theorem GlobalTheory.InertSign.core (hσ : σ * σ = 1) (hnz : e0 ≠ 0) (he0 : e0 ∈ ThSp D T (Λ (stdL D n)))
    (hI : ∀ L₁ L₂, SD D L₁ → SD D L₂ → ∀ e ∈ ThSp D T (Λ L₁), Iop D T (Λ L₁) (Λ L₂) e ∈ ThSp D T (Λ L₂) ∧
      Iop D T (Λ L₂) (Λ L₁) (Iop D T (Λ L₁) (Λ L₂) e) = e)
    (hII : ∀ L, SD D L → ∀ e ∈ ThSp D T (Λ L), Iop D T (Λ L) (Λ L) e = e)
    (hline : ∀ L, SD D L → ∀ F ∈ ThSp D T (Λ L), ∀ G ∈ ThSp D T (Λ L), G ≠ 0 → ∃ c : ℂ, F = c • G)
    (hmul : ∀ g h, ω (g * h) e0 = ω g (ω h e0))
    (hsm : ∀ g L, SD D L → ∀ F ∈ ThSp D T (Λ L), ∀ a : ℂ, ω g (a • F) = a • ω g F)
    (hin : ∀ k : GA D n, IntG D (k : GL (Fin n) (AE D)) → SuppInert D (k : GL (Fin n) (AE D)) → ω k e0 = e0)
    (hth : ∀ (h : GA D n) L, Moves D (h : GL (Fin n) (AE D)) L → ω h e0 ∈ ThSp D T (Λ L))
    (heq : ∀ (g h k : GA D n) L₁ L₂ M₁ M₂, Moves D (h : GL (Fin n) (AE D)) L₁ →
      Moves D ((g * h : GA D n) : GL (Fin n) (AE D)) L₂ → Moves D (k : GL (Fin n) (AE D)) M₁ →
      Moves D ((g * k : GA D n) : GL (Fin n) (AE D)) M₂ → ∀ F ∈ ThSp D T (Λ L₁),
        ω g (Iop D T (Λ L₁) (Λ M₁) F) = Iop D T (Λ L₂) (Λ M₂) (ω g F))
    (hbet : ∀ L₁ L₂ L₃, SD D L₁ → SD D L₂ → SD D L₃ → Bet D L₁ L₂ L₃ → ∀ e ∈ ThSp D T (Λ L₁), e ≠ 0 →
      Iop D T (Λ L₂) (Λ L₃) (Iop D T (Λ L₁) (Λ L₂) e) = Iop D T (Λ L₁) (Λ L₃) e)
    (htri : ∀ (P : Ideal (𝓞 D.host.E)) A B C, P.IsMaximal → (∀ a ∈ P, sgO D a ∈ P) → (∃ a, a - sgO D a ∉ P) →
      Tri D P A B C → ∀ e ∈ ThSp D T (Λ A), e ≠ 0 →
      Iop D T (Λ B) (Λ C) (Iop D T (Λ A) (Λ B) e) = σ • Iop D T (Λ A) (Λ C) e) :
    ∀ (h : GA D n) L, SuppInert D (h : GL (Fin n) (AE D)) → Moves D (h : GL (Fin n) (AE D)) L →
      ω h e0 = σ ^ lenQ D (stdL D n) L • Iop D T (Λ (stdL D n)) (Λ L) e0 := by sorry
