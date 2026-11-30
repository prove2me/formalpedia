-- Prove2me | Theorems.hex_93.hex_04.Thm_MarkovScattering_ChebyshevChamber_neighborNumerator_eq_spectralNumerator
-- name    : MarkovScattering.ChebyshevChamber.neighborNumerator_eq_spectralNumerator
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:28:35.116725+00:00
-- url     : https://prove2.me/theorems/9304f34e-b50f-59a4-9e78-c804d65eb84e
-- title:
--   The two numerator formulas for consecutive Chebyshev chambers agree
-- statement:
--   Let $d\ge3$ and $(a,b)$ be an odd-parity chamber center with $0<a<d$ and $0<b<d-1$. The weighted sum of the neighboring Morrow–Patterson kernel polynomials equals the diagonal second-kind Chebyshev mode formula at every real $(x,y)$. In the diagonal formula the coefficient of $U_{p-1}(x)U_{q-1}(y)$ is $8(-1)^a\lambda_{p,q}\sin(pa\pi/d)\sin(qb\pi/(d-1))$ on the positive triangular index set $p+q\le d-1$, with $\lambda_{p,q}=2\cos(p\pi/d)+2\cos(q\pi/(d-1))$.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/0acd4c63359c500d2f4025db16610e1507165367/MarkovScattering/ChebyshevChamberCoefficients.lean#L182-L205

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_4c.hex_c8.Def_MarkovScattering_ChebyshevChamberCoefficients

open scoped BigOperators
open Real Polynomial.Chebyshev MarkovScattering.ChebyshevChamber

theorem MarkovScattering.ChebyshevChamber.neighborNumerator_eq_spectralNumerator (d a b : ℤ)
    (ha : 0 < a) (ha' : a < d) (hb : 0 < b) (hb' : b < d - 1)
    (hodd : (a + b) % 2 = 1) (x y : ℝ) :
    neighborNumerator d a b x y = spectralNumerator d a b x y := by sorry
