-- Prove2me | Theorems.hex_6f.hex_a7.Thm_GlobalTheory_HatNF_top_density_dominated
-- name    : GlobalTheory.HatNF.top_density_dominated
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:08:35.129002+00:00
-- url     : https://prove2.me/theorems/6fa7d9b6-0717-5297-8aec-24888c2f9d0d
-- title:
--   Hat NF: top density dominated
-- statement:
--   The Hat NF construction uses the top density dominated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/TopDensityDominated.lean#L82-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/TopDensityDominated.lean#L82-L157

import Mathlib
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_Jets_BasicLiftAll
import Definitions.hex_d9.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_BesselIntegrals_BesselXiIntegrable
import Definitions.hex_33.hex_31.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WordBoundSmoothDecayingCoefficientsStatement
import Definitions.hex_db.hex_14.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegrableEmptyWordDensityDecayingCoefficientsStatement
import Definitions.hex_94.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CutoffCompExpIteratedDerivBounded
import Definitions.hex_4f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IteratedDerivBddOfEventuallyConst
import Definitions.hex_9c.hex_99.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_JdPolyOKPolynomialOperators
import Definitions.hex_01.hex_55.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NeZeroOfIsLocPt
import Definitions.hex_5f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AestronglyMeasurableTopVectorSmoothCoefficient
import Definitions.hex_10.hex_47.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HsInnerSelfEqNormSq
import Definitions.hex_3b.hex_f7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutFpmDecay
import Definitions.hex_5d.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDCCLower
import Definitions.hex_04.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularityAtPlaceOfSubadditive
import Definitions.hex_f9.hex_19.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TopDensityDominated
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_b7.hex_eb.Thm_GlobalTheory_HCXi_LeOne_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HatNF
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory

theorem GlobalTheory.HatNF.top_density_dominated : GlobalTheory.HCXi.BesselXiIntegrable → ∀ a : ℕ → ℕ, BasicLiftAll a → ∀ Cb : ℝ, ∃ Cc : ℝ, ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (p : KB.Pl P Wp Wq) (f : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (A₀ : ℝ) (p₀ : ℕ) (χ : ℝ → ℝ) (N : ℕ) (w : List C.Letter), C6.IsCut0 χ → KB.InDDplus2 P p.l0 p.T.base Cb p.Θ → B.CkOn ⊤ (B.GV P.k P.r) f → (∀ m : ℕ, B.InCC A₀ m f) → Cc * ((P.r : ℝ) + 1) ^ 4 * ((N : ℝ) * (2 * (P.r : ℝ) + P.k + 1) ^ 2 + (2 * (P.r : ℝ) + P.k + 1) ^ 3) ≤ A₀ - (((2 * P.r + 2) * p₀ : ℕ) : ℝ) → N * (1 + 2 * a P.r) ≤ 2 * p₀ → KB.CutWord P p.l0 w → w.length ≤ N → (∀ ε : ℝ, 0 < ε → AEStronglyMeasurable (fun c : Fin (P.r + 1) → ℂ => TBB.Ew p (fun _ => 1) (mulG p.T.base (fun y => χ (y / ε) * y ^ p₀) f) (P.r + 1) w (TBB.bigPt P.r c)) volume) ∧ ∃ h : (Fin (P.r + 1) → ℂ) → ℝ, Integrable h ∧ ∀ ε : ℝ, 0 < ε → ∀ c₀ : Fin (P.r + 1) → ℂ, ‖(fun c : Fin (P.r + 1) → ℂ => TBB.Ew p (fun _ => 1) (mulG p.T.base (fun y => χ (y / ε) * y ^ p₀) f) (P.r + 1) w (TBB.bigPt P.r c)) c₀‖ ≤ h c₀ := by sorry
