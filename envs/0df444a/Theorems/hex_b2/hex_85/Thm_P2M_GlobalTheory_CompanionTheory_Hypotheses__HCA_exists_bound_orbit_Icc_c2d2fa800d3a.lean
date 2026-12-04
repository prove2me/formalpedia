-- Prove2me | Theorems.hex_b2.hex_85.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_exists_bound_orbit_Icc_c2d2fa800d3a
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_exists_bound_orbit_Icc_c2d2fa800d3a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:06:02.165419+00:00
-- url     : https://prove2.me/theorems/b285ebec-c1c7-591f-99d4-43fab77b5410
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA exists bound orbit Icc c2d2fa800d3a: P2 M Global Theory Companion Theory Hypotheses  HCA exists bound orbit Icc c2d2fa800d3a
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA exists bound orbit Icc c2d2fa800d3a construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA exists bound orbit Icc c2d2fa800d3a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AnalyticVectorExponentialSeries.lean#L135-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AnalyticVectorExponentialSeries.lean#L135-L146

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_15.hex_08.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionOfSmoothVector
import Definitions.hex_49.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AnalyticVectorExponentialSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
variable {n : ℕ} {G : Set (Matrix (Fin n) (Fin n) ℂ)} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {v : H}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_exists_bound_orbit_Icc_c2d2fa800d3a [CompleteSpace H] (hc : ∀ v, ContinuousOn (fun g => π g v) G)
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ HCSS.lieOf G) :
    ∃ B : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖π (NormedSpace.exp (s • X))‖ ≤ B := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«exists_bound_orbit_Icc» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_exists_bound_orbit_Icc_c2d2fa800d3a
