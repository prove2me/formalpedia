-- Prove2me | Theorems.hex_d6.hex_48.Thm_BrickworkPorterThomas_Convergence_output_basic
-- name    : BrickworkPorterThomas.Convergence.output_basic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:49:37.908596+00:00
-- url     : https://prove2.me/theorems/d648b693-d9d0-47e8-8c3c-abf019df0ab2
-- title:
--   Basic properties of the brickwork and Haar output laws
-- statement:
--   For $n=2M$ qubits, depth $l$ and output string $b$, the output law $P$ of $p_U(b)=|\langle b|U|0^n\rangle|^2$ for $U\sim\mathcal C(l)$ and the Haar output law $Q$ (for $U$ Haar on $\mathrm{SU}(2^n)$) are probability measures supported in $[0,1]$, and their moments are the corresponding moments of the matrix entry:
--
--   $$
--   \int x^j\,dP=\mathbb E_{U\sim\mathcal C(l)}\big[|U_{b,0^n}|^{2j}\big],\qquad \int x^j\,dQ=\mathbb E_{U\sim\mu_H}\big[|U_{b,0^n}|^{2j}\big].
--   $$
--
--   These are the elementary facts behind Definitions 2.1 and 2.4 of the source (the circuit is a product of unitaries, so its output probabilities lie in $[0,1]$).
-- source:
--   Sen, Hunter-Jones, Local random quantum circuits converge to the Porter-Thomas distribution in polynomial depth, STOC 2027 submission #118, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/118.pdf, Definitions 2.1–2.4, p. 5

import Mathlib
import Definitions.hex_0e.hex_d4.Def_BrickworkPorterThomas_Convergence_Circuit
import Definitions.hex_db.hex_6d.Def_FoundationsRL_DECLower_tvDist

namespace BrickworkPorterThomas.Convergence

open MeasureTheory

theorem output_basic (M l : ℕ) (b : Bits (2 * M)) :
    IsProbabilityMeasure (outputLaw M l b) ∧ outputLaw M l b (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
    IsProbabilityMeasure (haarOutputLaw (2 * M) b) ∧
    haarOutputLaw (2 * M) b (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
    (∀ j : ℕ, ∫ x, x ^ j ∂outputLaw M l b =
      ∫ U, (‖U b (zeroBits (2 * M))‖ ^ 2) ^ j ∂circuitLaw M l) ∧
    (∀ j : ℕ, ∫ x, x ^ j ∂haarOutputLaw (2 * M) b =
      ∫ U, (‖U b (zeroBits (2 * M))‖ ^ 2) ^ j ∂haarLaw (2 * M)) := by sorry

end BrickworkPorterThomas.Convergence
