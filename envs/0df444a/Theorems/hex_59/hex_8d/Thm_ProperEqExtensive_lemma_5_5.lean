-- Prove2me | Theorems.hex_59.hex_8d.Thm_ProperEqExtensive_lemma_5_5
-- name    : ProperEqExtensive.lemma_5_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:56.959561+00:00
-- url     : https://prove2.me/theorems/598db467-be53-5795-b050-855bf9cc8366
-- title:
--   Lemma 5.5 — fixed points of a piecewise-linear parameterized circuit are the solutions of a polynomial-size LCP affine in ε
-- statement:
--   There is a polynomial bound such that for every piecewise linear arithmetic circuit $F:[0,1]\times[0,1]^m\to[0,1]^m$ there is a linear complementarity problem family $\mathrm{LCP}(\varepsilon)$, of encoded size polynomial in the size of $F$, whose data are affine in $\varepsilon$ ($M_0+\varepsilon M_1$, $q_0+\varepsilon q_1$) and such that for every $\varepsilon>0$ the projections of its solutions on $m$ fixed coordinates are exactly the points $z\in[0,1]^m$ with $F(\varepsilon,z)=z$.
--
--   Differences from the source:
--   - reading: "parameters are linear functions of ε" → M(ε) = M₀ + εM₁, q(ε) = q₀ + εq₁; reason: linear functions of one variable with constant terms
--   - reading: "whose solutions correspond to points z" → a fixed coordinate selection maps the solution set of LCP(ε) onto the fixed-point set in [0,1]^m; reason: the proof keeps z among the LCP variables
--   - reading: "of size poly(size(F))" → one polynomial bound n ↦ n^k + k on code lengths, uniform over F; reason: size = encoding length
-- source:
--   Zhang, Anagnostides, Fragkia, Balcan and Sandholm, The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games, arXiv:2602.10096v1, Lemma 5.5, p. 14 (PDF 16)

import Mathlib
import Definitions.hex_4f.hex_8a.Def_ProperEqExtensive_Circuit

namespace ProperEqExtensive

/-- arXiv:2602.10096v1, Lemma 5.5, p. 14 (PDF 16): there is a polynomial bound such that every
piecewise linear arithmetic circuit `F : [0,1] × [0,1]^m → [0,1]^m` has a linear complementarity
problem family `LCP(ε)`, of size polynomial in the size of `F`, whose data are linear (affine)
functions of `ε` and whose solutions correspond (through a fixed choice of `m` coordinates) to the
points `z ∈ [0,1]^m` with `F(ε, z) = z`, for every `ε > 0`. -/
theorem lemma_5_5 :
    ∃ k : ℕ, ∀ (m : ℕ) (F : Circuit), F.HasShape (m + 1) m → F.IsPL → F.MapsCube (m + 1) m →
      ∃ L : LCPFamily m, (encLCP L).length ≤ (encCircuit F).length ^ k + k ∧
        ∀ ε : ℝ, 0 < ε →
          {z : Fin m → ℝ | z ∈ cube m ∧ F.toFun m (Fin.cons ε z : Fin (m + 1) → ℝ) = z} =
            {z | ∃ v, L.Solves ε v ∧ z = fun i => v (L.proj i)} := by sorry

end ProperEqExtensive
