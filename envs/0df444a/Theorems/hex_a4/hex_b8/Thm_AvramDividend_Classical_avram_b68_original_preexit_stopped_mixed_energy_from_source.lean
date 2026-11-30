-- Prove2me | Theorems.hex_a4.hex_b8.Thm_AvramDividend_Classical_avram_b68_original_preexit_stopped_mixed_energy_from_source
-- name    : AvramDividend.Classical.avram_b68_original_preexit_stopped_mixed_energy_from_source
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-13T12:41:24.257191+00:00
-- url     : https://prove2.me/theorems/a4b89fe3-cbb3-4682-9905-0afbd0eb406f
-- title:
--   Original physical pre-ruin pre-upcrossing finite-mixed stopped source mesh expected energy uniformly bounded
-- statement:
--   The B61 original mixed Gaussian and compensated finite-jump stopped physical grid square-energy estimate needs a bound on the selected negative-jump cells. On cells that lie entirely inside the genuine original pre-ruin clock and below the actual source upper exit, the original source is between -x and b at both ends. B67 bounds the original drift-corrected source increment by x+b+T|X.c| for every selected cell, without any a priori global second moment for negative jump marks. The B61 inequality then gives a mesh-cardinality-independent expected square energy from the Gaussian no-contact sum, duration squares and finite expected marked jump count. The assumptions explicitly require the physical source path end-point lower bound and genuine pre-upward-exit conditions. The final ruin-crossing negative jump, on which the compact bound can fail, remains excluded; it must be treated by the nonlinear generator/signed overshoot ledger. This lemma does not claim that the stated Gaussian energy/integrability hypotheses follow merely from Standing.
-- source:
--   Proved B61 physical original source mixed stopped square-energy theorem and B67 original compact source drift-corrected increment bound; Avram Palmowski Pistorius 2007 Proposition 4(i), Section 5.4.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_a1.hex_51.Def_AvramDividend_Classical_TwoSidedExit
import Theorems.hex_0b.hex_f8.Thm_AvramDividend_Classical_avram_b60_original_compact_jumpless_gaussian_jumpcell_square_split
import Theorems.hex_f3.hex_db.Thm_AvramDividend_Classical_avram_b58_original_selected_negative_jump_cells_uniform_count_L1
import Theorems.hex_58.hex_66.Thm_AvramDividend_Classical_avram_b61_original_compact_mixed_source_uniform_expected_square_energy
import Theorems.hex_ae.hex_b9.Thm_AvramDividend_Classical_avram_b67_original_preupper_X_centered_cell_bound
open MeasureTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal BigOperators
noncomputable section

theorem AvramDividend.Classical.avram_b68_original_preexit_stopped_mixed_energy_from_source
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hFinite : X.ν (Iio (0 : ℝ)) ≠ ⊤)
    (T : ℝ≥0) (S : Finset ℕ) (s t : ℕ → Ω → ℝ≥0)
    (V : ℕ → Ω → ℝ) (J : Ω → Finset ℕ)
    (x b d : ℝ) (hxb : 0 ≤ x + b)
    (hCell : ∀ ω i, i ∈ S → s i ω ≤ t i ω ∧ t i ω ≤ T)
    (hLower : ∀ ω i, i ∈ S →
      -x ≤ X.X (s i ω) ω ∧ -x ≤ X.X (t i ω) ω)
    (hBeforeUp : ∀ ω i, i ∈ S →
      (s i ω : ℝ≥0∞) < twoSidedExitUpTime X b ω ∧
      (t i ω : ℝ≥0∞) < twoSidedExitUpTime X b ω)
    (hJsub : ∀ ω, J ω ⊆ S)
    (hJmeas : Measurable (fun ω : Ω => ((J ω).card : ℝ)))
    (hJdom : ∀ ω : Ω, ((J ω).card : ℝ) ≤
      (((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u, X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
        (Ioc 0 T ×ˢ Iio (0 : ℝ))).toReal)
    (hNoJump : ∀ ω i, i ∈ S → i ∉ J ω →
      X.X (t i ω) ω - X.X (s i ω) ω -
        ((t i ω - s i ω : ℝ≥0) : ℝ) * X.c =
          V i ω + d * ((t i ω - s i ω : ℝ≥0) : ℝ))
    (hEmeas : Measurable (fun ω =>
      ∑ i ∈ S, (X.X (t i ω) ω - X.X (s i ω) ω -
        ((t i ω - s i ω : ℝ≥0) : ℝ) * X.c)^2))
    (hGI : Integrable (fun ω => ∑ i ∈ S, (V i ω)^2) P)
    (hDI : Integrable (fun ω => ∑ i ∈ S,
      (((t i ω - s i ω : ℝ≥0) : ℝ))^2) P) :
    let E : Ω → ℝ := fun ω =>
      ∑ i ∈ S, (X.X (t i ω) ω - X.X (s i ω) ω -
        ((t i ω - s i ω : ℝ≥0) : ℝ) * X.c)^2
    let G : Ω → ℝ := fun ω => ∑ i ∈ S, (V i ω)^2
    let D : Ω → ℝ := fun ω =>
      ∑ i ∈ S, (((t i ω - s i ω : ℝ≥0) : ℝ))^2
    Integrable E P ∧ (∫ ω, E ω ∂P) ≤
      2 * (∫ ω, G ω ∂P) + 2 * d^2 * (∫ ω, D ω ∂P) +
        (x + b + (T : ℝ) * |X.c|)^2 * ((T : ℝ≥0∞) * X.ν (Iio (0 : ℝ))).toReal := by sorry
