-- Prove2me | Theorems.hex_c9.hex_21.Thm_MindUpload_FoldedAliasing_sharpTwoClockAliasThreshold
-- name    : MindUpload.FoldedAliasing.sharpTwoClockAliasThreshold
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-07T18:37:11.720331+00:00
-- url     : https://prove2.me/theorems/c9213fd3-8aee-54d3-833d-73c081397e32
-- title:
--   The first integer-frequency alias shared by two odd coprime sampling rates
-- statement:
--   The HumanFlux resource guide records sampling frequency alongside EEG features. Consider a noiseless calibration tone of unknown nonnegative integer frequency $f$ (in a fixed unit), observed separately at two exact integer sampling rates $m<n$. Assume $m\ge3$ and $m,n$ are odd and coprime. Each recording retains only its folded frequency, not a signed Fourier bin: at rate $d$, if $r=f\bmod d\in\{0,\ldots,d-1\}$, the observed value is $\min(r,d-r)$.
--
--   Two frequencies $g<f$ give the same folded value at rate $d$ exactly when $d$ divides $f-g$ or $f+g$. Prove that if they agree at both rates, then
--   $$
--    2 f \ge m+n.
--   $$
--   Show that this is sharp: the frequencies $(m+n)/2$ and $(n-m)/2$ agree at both rates. Thus the integer band from zero through $(m+n)/2-1$ is identifiable, but admitting the next frequency already gives an ambiguity. For example, at rates 5 and 9 the first pair is 2 and 7; they differ by 5 and sum to 9. The choice between a positive or negative residue can differ between rates, so treating both observations as signed residues can give an incorrect uniqueness range.
--
--   This is the ideal single-tone, integer-grid case of real-waveform multirate aliasing. The Lean statement takes the folded-bin equivalence in divisibility form. It makes no guarantee for noninteger tones, noise, phase-aware observations, multicomponent signals, or physiological inference. For broader real-waveform frequency estimation, see An Efficient CRT Based Algorithm for Frequency Determination from Undersampled Real Waveform, Sensors 23(1), 452, doi:10.3390/s23010452.
-- source:
--   https://mind-upload.com/projects/resources/

import Mathlib.Data.Nat.GCD.Basic

namespace MindUpload.FoldedAliasing

theorem sharpTwoClockAliasThreshold
    (m n : ℕ) (hm : 3 ≤ m) (hmn : m < n)
    (cop : Nat.Coprime m n) (oddm : m % 2 = 1) (oddn : n % 2 = 1) :
    let sameFolded := fun f g : ℕ =>
      (m ∣ f - g ∨ m ∣ f + g) ∧ (n ∣ f - g ∨ n ∣ f + g)
    (∀ f g : ℕ, g < f → sameFolded f g → m+n ≤ 2*f) ∧
    ((n-m)/2 < (m+n)/2 ∧ sameFolded ((m+n)/2) ((n-m)/2)) := by sorry

end MindUpload.FoldedAliasing
