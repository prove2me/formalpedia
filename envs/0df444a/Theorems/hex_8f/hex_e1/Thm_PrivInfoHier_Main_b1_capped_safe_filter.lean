-- Prove2me | Theorems.hex_8f.hex_e1.Thm_PrivInfoHier_Main_b1_capped_safe_filter
-- name    : PrivInfoHier.Main.b1_capped_safe_filter
-- status  : Open
-- author  : @madhavs
-- created : 2026-12-08T18:07:26.532194+00:00
-- url     : https://prove2.me/theorems/8fe15cf6-ca17-5fb4-864d-8132817042a3
-- title:
--   The capped safe-prefix filter has zero privacy loss
-- statement:
--   Cap the Appendix B.1 filter at a deterministic horizon $N\ge2$. It releases safe rounds through the first indicator that signals an unsafe next round, or all $N$ rounds if that signal has yet to appear. Its stopping time is measurable and mechanism-level, and its stopped transcript is $(0,0)$-private for every ordered database pair and every adaptive request strategy. The requirement $N\ge2$ lets the second-round decision distinguish two paths even with a fixed random seed.
-- source:
--   Finite-horizon adaptation of Taylor, Vippathalla and Coon, An Information Hierarchy of Privacy Filters and Odometers, Appendix B.1, pp. 17–18, arXiv:2611.03130v1, https://arxiv.org/abs/2611.03130v1

import Mathlib
import Definitions.hex_de.hex_04.Def_PrivInfoHier_Main_Model
import Definitions.hex_5a.hex_c6.Def_PrivInfoHier_Main_Filter
import Definitions.hex_0b.hex_b9.Def_PrivInfoHier_Main_B1

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PrivInfoHier.Main

theorem b1_capped_safe_filter (𝒳 ℛ : Type) [Nonempty 𝒳] [MeasurableSpace ℛ] [Nonempty ℛ]
    (θ : Set.Ioo (0 : ℝ) 1) (N : ℕ) (hN : 2 ≤ N) :
    let T : Unit × Path ℛ (B1Out 𝒳) → ℕ := fun ω =>
      sInf {k : ℕ | k = N ∨ ∃ j : ℕ, k = j + 1 ∧ (ω.2 j).2.e = true}
    Measurable T ∧ IsMechanismLevel (b1Process 𝒳 ℛ θ) T ∧
    IsValid (b1Process 𝒳 ℛ θ) (fun _ _ => True) 0 0 (Measure.dirac ()) T := by sorry

end PrivInfoHier.Main
