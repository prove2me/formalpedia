-- Prove2me | Theorems.hex_72.hex_03.Thm_GlobalTheory_ThK_Dbl_Inert_triv
-- name    : GlobalTheory.ThK.Dbl.Inert.triv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:41:47.441287+00:00
-- url     : https://prove2.me/theorems/7203fe81-d1b3-5227-8e91-c6b2e49b5917
-- title:
--   Inert: triv
-- statement:
--   The Inert construction uses the triv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/LocUnrInertN.lean#L20-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/LocUnrInertN.lean#L20-L73

import Definitions.hex_86.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_UnramDoublingInert
import Definitions.hex_3b.hex_1a.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LocUnrInertN
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Inert
open MeasureTheory Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.SphericalSectionVariables

theorem GlobalTheory.ThK.Dbl.Inert.triv {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] [CompleteSpace L] {ϖ : Lˣ} {σ : L →+* L} {q n : ℕ}
    (hU : IsUnramInv (ϖ : L) σ q) [MeasurableSpace (GU σ n)] [BorelSpace (GU σ n)] (μ : Measure (GU σ n)) [μ.IsHaarMeasure]
    (hμ : μ (KU σ n) = 1) {s : ℂ} (hs : (n : ℝ) / 2 < s.re) {Φ : GD σ n → ℂ} (hΦ : IsSphSec σ q n 1 s Φ) :
    Integrable (fun g => Φ (io1 σ n g)) μ ∧ (∫ g, Φ (io1 σ n g) ∂μ) *
      ∏ i ∈ Finset.range n, (1 - (-1) ^ (n - (i + 1)) * (q : ℂ) ^ (-(2 * s + (i + 1 : ℕ))))⁻¹ =
      ∏ i ∈ Finset.range n, (1 - ((q ^ 2 : ℕ) : ℂ) ^ (-(s + n / 2 - i)))⁻¹ := by sorry
