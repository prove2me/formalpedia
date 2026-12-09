-- Prove2me | Theorems.hex_ba.hex_bf.Thm_Noba2021_Bridges_narrowEpisodeCashCountUpper
-- name    : Noba2021.Bridges.narrowEpisodeCashCountUpper
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:58:58.801317+00:00
-- url     : https://prove2.me/theorems/babff0bb-ef5d-542f-bfc9-e74be83beba2
-- title:
--   Narrow-band contact counts bound the normalized cumulative cash above
-- statement:
--   An inactive cash difference stays constant throughout each phase and has no atom at its starting contact. The reserve-gap bound therefore limits every active phase to a single width increment.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_b8.hex_0e.Thm_Noba2021_Bridges_countOfMonotoneClockPrefix
import Mathlib
open MeasureTheory Set Filter Function
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.narrowEpisodeCashCountUpper (L R : StieltjesFunction ℝ) (ε : ℝ) (hε : 0<ε)
    (hLN : ∀ t<0,L t=0) (hRN : ∀ t<0,R t=0)
    (hg : ∀ t, L t-R t ∈ Icc 0 ε) (U D : ℕ → WithTop ℝ≥0)
    (h : ∀ i, U i≤D i ∧ D i≤U (i+1))
    (hf : ∀ t : ℝ≥0, ∃ n, (t:WithTop ℝ≥0)<U n)
    (hs : ∀ (i : ℕ) (s r : ℝ≥0), U i=(s:WithTop ℝ≥0) → D i=(r:WithTop ℝ≥0) → s<r)
    (hr : ∀ (i : ℕ) (r s : ℝ≥0), D i=(r:WithTop ℝ≥0) → U (i+1)=(s:WithTop ℝ≥0) → r<s)
    (h0 : ∀ t : ℝ≥0, (t:WithTop ℝ≥0)<U 0 → L t=0 ∧ R t=0)
    (hU : ∀ (i : ℕ) (s : ℝ≥0), U i=(s:WithTop ℝ≥0) → R s=leftLim R (s:ℝ) ∧
        ∀ (t : ℝ≥0), t≥s → (t:WithTop ℝ≥0)<D i → R t=R s)
    (hD : ∀ (i : ℕ) (r : ℝ≥0), D i=(r:WithTop ℝ≥0) → L r=leftLim L (r:ℝ) ∧
        ∀ (t : ℝ≥0), t≥r → (t:WithTop ℝ≥0)<U (i+1) → L t=L r) :
    ∀ t : ℝ≥0,
      ENNReal.ofReal (L t/ε) ≤ (∑' i, if U i≤(t:WithTop ℝ≥0) then (1:ℝ≥0∞) else 0) ∧
      ENNReal.ofReal (R t/ε) ≤ (∑' i, if D i≤(t:WithTop ℝ≥0) then (1:ℝ≥0∞) else 0) := by sorry
