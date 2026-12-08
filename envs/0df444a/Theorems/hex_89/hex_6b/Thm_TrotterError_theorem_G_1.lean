-- Prove2me | Theorems.hex_89.hex_6b.Thm_TrotterError_theorem_G_1
-- name    : TrotterError.theorem_G_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:10:02.900548+00:00
-- url     : https://prove2.me/theorems/896be7b3-4e29-56ee-ad44-ee088ef9e020
-- title:
--   Theorem G.1 — clustered Hamiltonians: error O(d'^{(1+p)p/2}h_Bt^{p+1}), r = O(h_B^{1/p}t^{1+1/p}/ε^{1/p}), r = O(h_B^{o(1)}t^{1+o(1)}/ε^{o(1)}) (corrected: p ≥ 1 in (252))
-- statement:
--   Let $H=A+\sum_lH^{(2)}_l$ be a clustered Hamiltonian in which every qubit lies in the support of at most $d'$ terms, $h_B=\sum_l\|H^{(2)}_l\|$, and $S(t)$ an $\Upsilon$-stage product formula with $|a|\le1$ over the summands $-iA,-iH^{(2)}_1,\dots$ that is of order $p$ for them. (252) For $p\ge1$ there is $C$ depending only on $p,\Upsilon$ with $\|S(t)-e^{-itH}\|\le Cd'^{(1+p)p/2}h_Bt^{p+1}$ for all $t\ge0$. (253) For $p\ge1$ there is $C>0$ depending on $p,\Upsilon,d'$ with $\|S(t/r)^r-e^{-itH}\|\le\varepsilon$ whenever $t\ge0$, $\varepsilon>0$ and the integer $r\ge1$ satisfies $r\ge Ch_B^{1/p}t^{1+1/p}/\varepsilon^{1/p}$. (254) For every $\delta>0$ there is $p_0$ such that for every $p\ge p_0$ (and every $\Upsilon,d'$) there is $C>0$ with $\|S(t/r)^r-e^{-itH}\|\le\varepsilon$ whenever $h_B\ge1$, $t\ge1$, $0<\varepsilon<1$ and $r\ge Ch_B^{\delta}t^{1+\delta}/\varepsilon^{\delta}$, $r\ge1$ an integer.
--
--   Differences from the source:
--   - correction: (252) for every order p → p ≥ 1 in (252); reason: boundary convention: at p = 0 the order condition is empty and the bound fails: H = A ≠ 0 with no inter-party terms (h_B = 0), Υ = 1, a = 2 gives S(t) = e^{−2itA} ≠ e^{−itA} while the right side is 0; the proof (249)-(251) needs at least one commutator, and (253)-(254) already require p ≥ 1
--   - generalization: S(t) a pth-order formula as in (78), S(t) = e^{−ita_ΥA}∏_l e^{−ita_(Υ,l)H^(2)_l}⋯e^{−ita_1A}∏_l e^{−ita_(1,l)H^(2)_l} → any Υ-stage formula (15) over the summands −iA, −iH^(2)_1, …, −iH^(2)_L, with any permutations; reason: (78) is the case where every stage applies the H^(2)_l first and A last; the proof (via Theorem 11) does not use the ordering
--   - generalization: S is a pth-order product formula (S(t) = e^{tH} + O(t^{p+1}) for the formula) → only the order condition ‖S(t) − e^{tH}‖ ≤ c|t|^{p+1} near t = 0 for the given summands H_γ (`F.IsOrder p H`); reason: a formula of order p for all summands satisfies it for the given ones; the proof (Section 3.3, Appendices B-C) uses only this order condition
--   - reading: each qubit is interacted with at most a constant number d' of qubits → each qubit lies in the support of at most d' of the terms H^(1)_l, H^(2)_l; reason: the property used in (251): a support of m qubits meets at most m d' terms
--   - reading: (252) O(d'^{(1+p)p/2} h_B t^{p+1}), (253) r = O(…) suffices, (254) r = O(h_B^{o(1)}t^{1+o(1)}/ε^{o(1)}) for p large → (252) ∃ C(p, Υ) for all t ≥ 0; (253) ∃ C(p, Υ, d'), r ≥ C h_B^{1/p}t^{1+1/p}ε^{−1/p} ⇒ error ≤ ε; (254) ∀ δ > 0 ∃ p₀ ∀ p ≥ p₀ ∃ C(p, Υ, d'), for h_B ≥ 1, t ≥ 1, 0 < ε < 1 (the large-argument O convention of p. 10); reason: d' is a constant (it is kept explicit in (252) as printed); o(1) is read as an arbitrary δ > 0 reached by taking p large (p. 22)
--   - reading: clustered Hamiltonian: terms on at most two qubits, norm at most one, A within parties, B between parties → `ClusteredHam`: Hermitian terms with given supports (at most two qubits), the A-terms inside one party, each B-term on two qubits of different parties; reason: the setting of (74)/(245)
--   - reading: a product formula with Υ stages → Υ ≥ 1; reason: a product formula has at least one stage; for Υ = 0 (S = I) the bound fails already at p = 0 with H = I (‖I − e^{t}‖ grows like e^{t})
--   - encoding: operators on a finite-dimensional Hilbert space, spectral norm → complex square matrices `Op ι = Matrix ι ι ℂ` over a finite index type, Mathlib's L2 operator norm (`Matrix.Norms.L2Operator`); summands, stages and other indices 0-based (`Fin Γ`); reason: Section 2.1 (p. 9) fixes exactly this setting; 0-based indices are a relabelling
-- source:
--   Childs, Su, Tran, Wiebe, Zhu, A Theory of Trotter Error, arXiv:1912.08854v3, Theorem G.1, p. 63

import Definitions.hex_64.hex_7b.Def_TrotterError_Clustered
import Definitions.hex_17.hex_78.Def_TrotterError_ProductFormula

open scoped Matrix.Norms.L2Operator

namespace TrotterError

open ProductFormula

/-- **Theorem G.1** (Product-formula decomposition of evolutions of clustered Hamiltonians),
arXiv:1912.08854v3, p. 63. Let `H = A + Σ_l H^{(2)}_l` be a clustered Hamiltonian (75) in which
every qubit is in the support of at most `d'` terms, with interaction strength
`h_B = Σ_l ‖H^{(2)}_l‖`, and `S(t)` a `p`th-order `Υ`-stage product formula (coefficients
`|a| ≤ 1`) for `e^{−itH}` over the summands `−iA, −iH^{(2)}_1, …` of (75). Then
* (252) for `p ≥ 1`, `‖S(t) − e^{−itH}‖ ≤ C d'^{(1+p)p/2} h_B t^{p+1}` for all `t ≥ 0`, with `C`
  depending only on `p`, `Υ`;
* (253) for `p ≥ 1`, accuracy `ε` is reached with a Trotter number `r = O(h_B^{1/p} t^{1+1/p}/ε^{1/p})`:
  there is `C` (depending on `p`, `Υ`, `d'`) with `‖S(t/r)^r − e^{−itH}‖ ≤ ε` whenever `t ≥ 0`,
  `ε > 0` and the integer `r ≥ 1` satisfies `r ≥ C h_B^{1/p} t^{1+1/p} / ε^{1/p}`;
* (254) choosing `p` large, `r = O(h_B^{o(1)} t^{1+o(1)} / ε^{o(1)})`: for every `δ > 0` there is
  `p₀` such that for every `p ≥ p₀` there is `C` (depending on `p`, `Υ`, `d'`) with
  `‖S(t/r)^r − e^{−itH}‖ ≤ ε` whenever `h_B ≥ 1`, `t ≥ 1`, `0 < ε < 1` and the integer
  `r ≥ 1` satisfies `r ≥ C h_B^δ t^{1+δ} / ε^δ`. -/
theorem theorem_G_1 :
    (∀ (p Υ : ℕ), 1 ≤ p → 1 ≤ Υ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V P : Type) [Fintype V] [DecidableEq V] (d' : ℕ) (Cl : ClusteredHam V P d')
        (F : ProductFormula Υ (Cl.L2 + 1)), F.CoeffBounded → F.IsOrder p Cl.gens →
        ∀ t : ℝ, 0 ≤ t →
          ‖F.S Cl.gens t - eT t (Hsum Cl.gens)‖ ≤
            C * (d' : ℝ) ^ ((1 + p) * p / 2 : ℝ) * Cl.hB * t ^ (p + 1)) ∧
    (∀ (p Υ d' : ℕ), 1 ≤ p → 1 ≤ Υ → ∃ C : ℝ, 0 < C ∧
      ∀ (V P : Type) [Fintype V] [DecidableEq V] (Cl : ClusteredHam V P d')
        (F : ProductFormula Υ (Cl.L2 + 1)), F.CoeffBounded → F.IsOrder p Cl.gens →
        ∀ t ε : ℝ, 0 ≤ t → 0 < ε → ∀ r : ℕ, 1 ≤ r →
          C * Cl.hB ^ (1 / (p : ℝ)) * t ^ (1 + 1 / (p : ℝ)) / ε ^ (1 / (p : ℝ)) ≤ (r : ℝ) →
            ‖F.S Cl.gens (t / r) ^ r - eT t (Hsum Cl.gens)‖ ≤ ε) ∧
    (∀ δ : ℝ, 0 < δ → ∃ p₀ : ℕ, ∀ p : ℕ, p₀ ≤ p → ∀ Υ d' : ℕ, 1 ≤ Υ → ∃ C : ℝ, 0 < C ∧
      ∀ (V P : Type) [Fintype V] [DecidableEq V] (Cl : ClusteredHam V P d')
        (F : ProductFormula Υ (Cl.L2 + 1)), F.CoeffBounded → F.IsOrder p Cl.gens →
        ∀ t ε : ℝ, 1 ≤ Cl.hB → 1 ≤ t → 0 < ε → ε < 1 → ∀ r : ℕ, 1 ≤ r →
          C * Cl.hB ^ δ * t ^ (1 + δ) / ε ^ δ ≤ (r : ℝ) →
            ‖F.S Cl.gens (t / r) ^ r - eT t (Hsum Cl.gens)‖ ≤ ε) := by sorry

end TrotterError
