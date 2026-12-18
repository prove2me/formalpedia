-- Prove2me | Theorems.hex_86.hex_97.Thm_DisjointSubsys_lemma_3
-- name    : DisjointSubsys.lemma_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:10:03.379486+00:00
-- url     : https://prove2.me/theorems/86974adc-0fc3-52b8-93b2-d260a635f3df
-- title:
--   Lemma 3 (corrected: $n_a\le n_b$ or $m=1$) — equal intervals: $\mathbb E\operatorname{tr}\rho_A^2\le\sum_i[\theta_i\alpha^i+C(\sqrt{D_a}\alpha)^iD_a/(D_AD_b)]$
-- statement:
--   **Lemma 3** (Asymptotic average purity for disjoint subintervals of equal size). For every $m\ge1$ there is a constant $C\ge0$, depending only on $m$, such that the following holds. Let $q\ge2$, and let $A=\bigcup_ia_i$, $B=\bigcup_ib_i$ consist of $m$ contiguous intervals $a_i$ of $n_a\ge1$ qudits alternating with $m$ contiguous intervals $b_i$ of $n_b\ge1$ qudits on a ring of $n=m(n_a+n_b)$ (even) qudits, at an arbitrary position, with $n_a\le n_b$ or $m=1$. Let $D_a=q^{n_a}$, $D_b=q^{n_b}$, $D_A=D_a^m$. Then for every unit initial vector $|\varphi\rangle$ and every depth $t\ge1$:
--   1. (Eq. (3.14))
--   $$\mathbb E_{U_t\sim\nu_t}\big[\operatorname{tr}(\rho_A(U_t)^2)\big]\le\sum_{i=0,\ i\text{ even}}^{2m}\Big[\theta_i\alpha(t)^i+C\,\frac{(\sqrt{D_a}\,\alpha(t))^i}{D_A}\,\frac{D_a}{D_b}\Big];$$
--   2. (Eq. (3.15)) for every even $i\le2m$, $\theta_i\alpha(t)^i=\binom{m}{i/2}\frac{1}{D_A}(\sqrt{D_a}\,\alpha(t))^i$,
--
--   where $\theta_i$ is the sum of the weights of the $i$-cut diagrams whose chords are each homologous to exactly one $A$-interval.
--
--   Differences from the source:
--   - correction: no relation between n_a and n_b → premise n_a ≤ n_b ∨ m = 1; reason: the proof bounds a diagram with j ≥ 1 chords homologous to intervals containing B subintervals by (1/D_a^{m−i/2})(D_a/D_b)^j and reads this as O(D_a/D_b), which needs D_a ≤ D_b. For m ≥ 2 and n_a > n_b the printed lemma is false: as t → ∞ the brickwork purity tends to the Haar value ≈ 1/D_A + 1/D_B while the bound tends to (1 + C D_a/D_b)/D_A, and D_A/D_B = (D_a/D_b)^m outgrows C·D_a/D_b as q → ∞. For m = 1 the bound holds for all n_a, n_b (it is implied by Lemma 2 with C ≥ 1). Theorem 1 applies the lemma only with n_a < n_b. See DISPROOF.md
--   - reading: O((√D_a α(t))^i/D_A · D_a/D_b), 'the constant in the error term for each i … is independent of the local dimension q and only depends on the count of the diagrams' → one constant C ≥ 0 chosen after m and before q, n_a, n_b, the position, φ and t; reason: p. 26 states the constant depends only on the diagram count, i.e. on m; one C for all i is the maximum of the per-i constants
--   - generalization: Lemma 3 states (3.14); the identity θ_i α(t)^i = binom(m,i/2)(√D_a α(t))^i/D_A appears in the proof (3.15) → conjunct 2 also asserts the identity (3.15); reason: the identity is the proof's evaluation of θ_i; conjunct 1 alone is the lemma
--   - encoding: θ_i 'correspond to diagrams with chords homologous to as many a_i as possible' → θ_i = Σ over i-cut annulus diagrams whose every chord's homologous interval is a single A-interval; reason: p. 26: 'θ_i counts those diagrams that have m − i/2 chords strictly homologous to A subintervals and i cuts'
--   - encoding: A = ∪ a_i, B = ∪ b_i with sizes n_a = n_A/m, n_b = n_B/m → equalSubsystem m n_a n_b r on the ring of m(n_a + n_b) qudits, any base site r; reason: the intervals alternate a_1 b_1 … a_m b_m as in Section 3; every placement is covered
--   - encoding: Σ_{i=0, i even}^{2m} → Σ over k = 0, …, m of the term with i = 2k; reason: same index set
--   - encoding: probabilities and expectations over U_t ∼ ν_t, ν_t the law of the depth-t brickwork circuit → the gate law gateLaw q n t (independent Haar gates on U(q²), product measure) and the circuit brickwork g; reason: ν_t is by Definition 1 the pushforward of this product measure under g ↦ brickwork g; Pr/E over U_t ∼ ν_t equal Pr/E over g of the same event/integrand composed with brickwork
-- source:
--   Fan, Hunter-Jones, Karch, Kum, Mittal, Quantum Complexity Dynamics for Disjoint Subsystems, arXiv:2609.00126v1, Lemma 3, p. 26 (with Eq. (3.15))

import Mathlib
import Definitions.hex_c6.hex_b0.Def_DisjointSubsys_States
import Definitions.hex_43.hex_7c.Def_DisjointSubsys_Brickwork
import Definitions.hex_c9.hex_ff.Def_DisjointSubsys_Subsystem
import Definitions.hex_d1.hex_c7.Def_DisjointSubsys_Diagrams

noncomputable section

namespace DisjointSubsys

open MeasureTheory

/-- **Lemma 3** (Asymptotic average purity for disjoint subintervals of equal size;
arXiv:2609.00126v1, p. 26, Eqs. (3.14)–(3.15)), corrected: `n_a ≤ n_b` (or `m = 1`).
For every `m ≥ 1` there is a constant `C ≥ 0`, depending on `m` only, such that for every local
dimension `q ≥ 2`, every `m` equal `A`-intervals of `n_a ≥ 1` qudits alternating with `m` equal
`B`-intervals of `n_b ≥ 1` qudits (`n = m(n_a + n_b)` even, any position `r` on the ring) with
`n_a ≤ n_b` or `m = 1`, every unit initial vector `φ` and every depth `t ≥ 1`
(`D_a = q^{n_a}`, `D_b = q^{n_b}`, `D_A = D_a^m`):
1. `E tr(ρ_A(U_t)²) ≤ Σ_{i even ≤ 2m} [θ_i α(t)^i + C (√D_a α(t))^i / D_A · D_a/D_b]` (3.14);
2. `θ_i α(t)^i = binom(m, i/2)/D_A · (√D_a α(t))^i` for every even `i ≤ 2m` (3.15). -/
theorem lemma_3 : ∀ m : ℕ, 1 ≤ m → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (q na nb : ℕ), 2 ≤ q → 1 ≤ na → 1 ≤ nb → (na ≤ nb ∨ m = 1) → Even (m * (na + nb)) →
    ∀ (r : Fin (m * (na + nb))) (φ : Config q (m * (na + nb)) → ℂ), IsUnitVec φ →
    ∀ t : ℕ, 1 ≤ t →
      (∫ g, purity (rhoA (equalSubsystem m na nb r) (brickwork g) φ) ∂gateLaw q (m * (na + nb)) t ≤
        ∑ k ∈ Finset.range (m + 1),
          (thetaEq q m na nb (2 * k) * alpha q t ^ (2 * k) +
            C * (Real.sqrt ((q : ℝ) ^ na) * alpha q t) ^ (2 * k) / (q : ℝ) ^ (m * na) *
              ((q : ℝ) ^ na / (q : ℝ) ^ nb))) ∧
      ∀ k ∈ Finset.range (m + 1),
        thetaEq q m na nb (2 * k) * alpha q t ^ (2 * k) =
          (Nat.choose m k : ℝ) / (q : ℝ) ^ (m * na) *
            (Real.sqrt ((q : ℝ) ^ na) * alpha q t) ^ (2 * k) := by sorry

end DisjointSubsys
