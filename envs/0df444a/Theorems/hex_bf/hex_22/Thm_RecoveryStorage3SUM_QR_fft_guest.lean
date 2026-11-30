-- Prove2me | Theorems.hex_bf.hex_22.Thm_RecoveryStorage3SUM_QR_fft_guest
-- name    : RecoveryStorage3SUM.QR.fft_guest
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:23:32.74056+00:00
-- url     : https://prove2.me/theorems/bf22e418-934b-5fe6-bad0-817b13af5edc
-- title:
--   The FFT program at any larger word width
-- statement:
--   This lemma is part of the verified word-RAM implementation of the query program (Algorithm 3) of the rational-$\varepsilon$ data structure for preprocessed 3SUM.
--
--   **Content.** The verified FFT program of Lemma 2.1, run at any word-width multiplier at least its own, computes the residue counts $\mathrm{cong}(r)=|\{(a,b)\in A'\times B':a+b\equiv_p r\}|$ within its time bound.
--
--   Composing all phases yields the program whose existence is asserted by the corresponding `Variant` theorem.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §3.2–3.3, Algorithms 2–3, pp.8–9

import Mathlib
import Definitions.hex_97.hex_e5.Def_RecoveryStorage3SUM_QR2

set_option autoImplicit false

namespace RecoveryStorage3SUM.QR

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR

/-- The explicit FFT guest `mainHS.prog` at any width multiplier `bF ≥ bFF H kp`: from the input
words `p, |as|, |bs|, as, bs` it halts within `mainCost + 1` steps with `cong(r)` in cell `r`. -/
theorem fft_guest (H kp bF : ℕ) (hbF : bFF H kp ≤ bF) (n p : ℕ) (as bs : List ℤ) (hp : 1 ≤ p)
    (hpH : p ≤ max H 2 * (n + 2) ^ max kp 5) (ha : as.length ≤ n) (hb : bs.length ≤ n)
    (has : as.Nodup) (hbs : bs.Nodup)
    (hA : ∀ a ∈ as, PolyBounded H kp n a) (hB : ∀ b ∈ bs, PolyBounded H kp n b)
    (N : ℕ) (f : ℕ → ℕ) (ω : Coins) :
    ∃ m, oexec N f mainHS.prog ω (mainCost p as.length bs.length + 1) 0 0
        (loadWords (wordWidth bF n)
          ((p : ℤ) :: (as.length : ℤ) :: (bs.length : ℤ) :: (as ++ bs))) = some m ∧
      ∀ r < p, (m (r : ℤ)).toNat = congCount as.toFinset bs.toFinset p r := by sorry

end RecoveryStorage3SUM.QR
