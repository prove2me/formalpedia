-- Prove2me | Theorems.hex_9c.hex_ea.Thm_MarkovScattering_ChargedSpectrum_Sites_physical_data_determine_model
-- name    : MarkovScattering.ChargedSpectrum.Sites.physical_data_determine_model
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:57:01.51793+00:00
-- url     : https://prove2.me/theorems/9ceaa117-6a0c-5ab1-bcbd-8398b7d7b7d2
-- title:
--   Finite signed on-shell calibration identifies the shared-site cubic model
-- statement:
--   For two finite shared-site cubic models with equal labelled masses and signed four-leg arrays, nonnegative masses and offset, positive scale, and weighted-dual frames, the common calibration is realized by real COM momenta. A single site permutation identifies the kernels and weights and makes all unnormalized finite-regulator coefficients equal in the measured modal source convention.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/ChargedSpectrumClosure.lean#L27-L53

import Definitions.hex_56.hex_4c.Def_MarkovScatteringCharged_ChargedSpectrumClosure

open MarkovScattering MarkovScattering.ChargedSpectrum.Sites
open MarkovScattering.ChargedSpectrum.Perturbation
open Matrix
noncomputable section
variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable {P Q : Matrix A A ℂ}

theorem MarkovScattering.ChargedSpectrum.Sites.physical_data_determine_model (F : Frame P) (H : Frame Q) (offset scale : ℝ)
    (hmid : 0 ≤ offset) (hs : 0 < scale) (hpos : ∀ a, 0 ≤ F.mass offset scale a)
    (mass : F.mass offset scale = H.mass offset scale) (readings : F.physicalRead offset scale = H.physicalRead offset scale)
    (π ρ : A → ℝ) (hF : ∀ a x, F.analyze a x = star (F.synth x a)*(π x : ℂ))
    (hH : ∀ a x, H.analyze a x = star (H.synth x a)*(ρ x : ℂ)) :
    let μ := F.mass offset scale
    let s := commonPhysicalEnergy μ offset
    (∀ a b c, PhysicalProbe (μ b) offset (μ c) (μ a) s (-s/2)) ∧
      ∃ E : A ≃ A, (∀ x y, Q x y = P (E x) (E y)) ∧ (∀ x, ρ x = π (E x)) ∧
        ∀ (n v : ℕ) (T : Matrix B B ℂ) (source : Fin n → B → A → ℂ),
          coefficient n v T Q ρ offset scale (H.siteSource source) =
          coefficient n v T P π offset scale (F.siteSource source) := by sorry
