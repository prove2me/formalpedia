-- Prove2me | Theorems.hex_86.hex_d9.Thm_P06_MycielskiSubstitutedDegreeStep
-- name    : P06_MycielskiSubstitutedDegreeStep
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T17:15:18.15915+00:00
-- url     : https://prove2.me/theorems/86d947d2-c405-5e54-8aef-79978357f269
-- title:
--   Degree bound for a substituted Mycielski source-composition step
-- statement:
--   For q≥2, suppose old coefficient polynomials have total degree at most d−1 and every chart substitution image has degree at most three; the explicit Mycielski recoloring of degree-one inputs indeed has degree at most three. If the substituted coefficients satisfy the displayed old-certificate identities, the source-parametric composition is zero at zero sources and one at the native sources, holding the substituted coefficients fixed, and its degree for linear source channels is at most 3(d−1)+3q+2. The theorem proves the polynomial substitution degree step; it still assumes the old-certificate identities and does not construct an iterated graph certificate, independent source-slot encoding, a compact shared circuit, or a time bound.
-- source:
--   Combines the published source-parametric Mycielski degree step with an independently proved ordinary polynomial substitution bound.

import Definitions.hex_63.hex_0b.Def_P06_MycielskiSubstitutedDegreeStepModel
open P06ActualMycielskiSlotStep Mycielski.SymbolicDegreeStep Mycielski.SymbolicSubstitution

theorem P06_MycielskiSubstitutedDegreeStep {σ V E : Type} [Fintype V] [Fintype E]
    {q : Nat} (hq : 2 ≤ q) (w : Nat → P) (x y : V → Nat → P)
    (left right : E → V) (src : Sources V E q)
    (hw : ∀ a, (w a).totalDegree ≤ 1)
    (hx : ∀ v a, (x v a).totalDegree ≤ 1)
    (hy : ∀ v a, (y v a).totalDegree ≤ 1) (hsrc : src.Linear)
    (apexSource : P) (hApex : apexSource.totalDegree ≤ 1)
    (oldQ : Nat → Slot V E q → MvPolynomial σ (ZMod 2))
    (recoloring : Nat → σ → P) (d : Nat)
    (hOld : ∀ a, a ≤ q → ∀ i, (oldQ a i).totalDegree ≤ d - 1)
    (hRecolor : ∀ a, a ≤ q → ∀ i, (recoloring a i).totalDegree ≤ 3)
    (oldCertificate : ∀ a ∈ Finset.range (q + 1),
      (∑ i : Slot V E q,
        substitutedCoefficients oldQ recoloring a i * oldClause q x y left right a i) = 1) :
    (∀ x0 s0 y0 : P, x0.totalDegree ≤ 1 → s0.totalDegree ≤ 1 → y0.totalDegree ≤ 1 →
      (recolor x0 s0 y0).totalDegree ≤ 3) ∧
    symbolicCertificate q w x y left right (zeroSources q) 0
      (substitutedCoefficients oldQ recoloring) = 0 ∧
    symbolicCertificate q w x y left right (nativeSources q w x y left right)
      (apexCoverage (q + 1) w) (substitutedCoefficients oldQ recoloring) = 1 ∧
    (symbolicCertificate q w x y left right src apexSource
      (substitutedCoefficients oldQ recoloring)).totalDegree ≤
        3 * (d - 1) + 3 * q + 2 := by sorry
