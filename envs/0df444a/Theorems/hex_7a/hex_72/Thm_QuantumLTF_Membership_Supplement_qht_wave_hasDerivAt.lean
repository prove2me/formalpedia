-- Prove2me | Theorems.hex_7a.hex_72.Thm_QuantumLTF_Membership_Supplement_qht_wave_hasDerivAt
-- name    : QuantumLTF.Membership.Supplement.qht_wave_hasDerivAt
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-06T17:20:58.253487+00:00
-- url     : https://prove2.me/theorems/7a72ee78-4174-5fc6-88a1-10141e18174e
-- title:
--   Derivative of a normalized Gaussian Hermite wave
-- statement:
--   The derivative of the $k$th normalized Gaussian Hermite wave is half the lowering term minus half the raising term. More precisely, for $k\\in\\mathbb N$ and $x\\in\\mathbb R$, the derivative is $[\\sqrt{k}\\,\\psi_{k-1}(x)-\\sqrt{k+1}\\,\\psi_{k+1}(x)]/2$, with the first term taken to vanish at $k=0$.
-- source:
--   Hermite sampling for Theorem 5.2 of Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3

import Mathlib
import Definitions.hex_64.hex_16.Def_Section5Verified_Section5HermiteWavefunctions

theorem QuantumLTF.Membership.Supplement.qht_wave_hasDerivAt (k : ℕ) (x : ℝ) :
    HasDerivAt (section5_hermite_wave k)
      ((Real.sqrt (k : ℝ) * section5_hermite_wave (k-1) x -
        Real.sqrt ((k : ℝ)+1) * section5_hermite_wave (k+1) x)/2) x := by sorry
