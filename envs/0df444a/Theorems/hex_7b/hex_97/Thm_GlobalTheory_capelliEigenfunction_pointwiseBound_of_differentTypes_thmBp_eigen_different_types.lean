-- Prove2me | Theorems.hex_7b.hex_97.Thm_GlobalTheory_capelliEigenfunction_pointwiseBound_of_differentTypes_thmBp_eigen_different_types
-- name    : GlobalTheory.capelliEigenfunction_pointwiseBound_of_differentTypes.thmBp_eigen_different_types
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:36:17.327254+00:00
-- url     : https://prove2.me/theorems/7b972de4-6d95-529e-950e-c69f7322dd99
-- title:
--   capelli Eigenfunction pointwise Bound of different Types: thm Bp eigen different types
-- statement:
--   The capelli Eigenfunction pointwise Bound of different Types construction uses the thm Bp eigen different types property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CapelliEigenfunctionPointwiseBoundOfDifferentTyp.lean#L33-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CapelliEigenfunctionPointwiseBoundOfDifferentTyp.lean#L33-L82

import Mathlib
import Definitions.hex_03.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Jets_SupWOfSup
import Definitions.hex_d9.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_BesselIntegrals_BesselXiIntegrable
import Definitions.hex_0a.hex_0d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Cut_BPEq
import Definitions.hex_3f.hex_22.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimENF
import Definitions.hex_e5.hex_cb.Def_Formalism_HermitianCurvature_HerGenC
import Definitions.hex_55.hex_db.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WithRightAction
import Definitions.hex_82.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WignerMapsThreePlacesExists
import Definitions.hex_4c.hex_0b.Def_Development_AbelianVarietyTheory_Statements_DiscreteSeriesShifts_AmapsShExists
import Definitions.hex_2f.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GridsAtPlaceLongCutNormaliserPositiveStatement
import Definitions.hex_09.hex_62.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliEigenfunctionBoundThreePlacesStatement
import Definitions.hex_aa.hex_66.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliEigenfunctionPointwiseBoundOfDifferentTyp
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BpJoin Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP2 Formalism.FourierDecayAlt.P.CutBPEq Formalism.QuantumDeterminants
open GlobalTheory GlobalTheory.capelliEigenfunction_pointwiseBound_of_differentTypes

theorem GlobalTheory.capelliEigenfunction_pointwiseBound_of_differentTypes.thmBp_eigen_different_types : GlobalTheory.HCXi.BesselXiIntegrable → P5.ThmPActualCpt → NFTopDomAll → ∀ C C₃ C₀ : ℝ, 0 ≤ C → 0 ≤ C₃ → 0 ≤ C₀ → ∃ C₄ Cc : ℝ, ∀ (P : M.Par) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (p : KB.Pl P Wp Wq) (f : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (b c A₀ : ℝ) (n₀ p₀ : ℕ) (lam lam' : Fin (2 * P.r + P.k + 1) → ℝ), StdNum C b c P lam → (n₀ = 0 ∧ ∃ l ∈ Finset.Icc 1 P.k, ((30 * (P.r + 1) ^ 2 + 6 : ℕ) : ℝ) ≤ |P.u l - P.u' l|) → 3 * (P.r + 1) ≤ 2 * p₀ → (p₀ : ℝ) ≤ C₀ * ((P.r : ℝ) + 1) ^ 2 → EigDec f A₀ lam' → Cc * ((P.r : ℝ) + 1) ^ 4 * (((3 * (P.r + 1) : ℕ) : ℝ) * (2 * (P.r : ℝ) + P.k + 1) ^ 2 + (2 * (P.r : ℝ) + P.k + 1) ^ 3) ≤ A₀ - (((2 * P.r + 2) * p₀ + n₀ * (P.r + 1) : ℕ) : ℝ) → (∀ s, |lam' s - lam s| + (((2 * P.r + 2) * p₀ + n₀ * (P.r + 1) : ℕ) : ℝ) ≤ c - 1) → TBB.RegularityBoundBigCell p f b C₃ (2 * p₀ + n₀) → TBB.ThmBpAt p f b C₄ n₀ p₀ := by sorry
