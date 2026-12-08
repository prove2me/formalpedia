-- Prove2me | Theorems.hex_4a.hex_b1.Thm_SustainedComplexity_corollary_S6
-- name    : SustainedComplexity.corollary_S6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:35:25.80542+00:00
-- url     : https://prove2.me/theorems/4ab1da33-9011-5b55-bc99-005bca818cf8
-- title:
--   Corollary S6 (corrected: 1 − 9ε^{−2}2^{−γn+2|A|} as in Eq. (192) for the printed 1 − 9ε^{−2}2^{−γn}) — random product states have zero late-time complexity on small cubic regions
-- statement:
--   Let $H$ be an $n$-qubit local extensive translation-invariant Hamiltonian with non-degenerate spectral gaps on the periodic $D$-dimensional lattice. Fix positive constants $\nu<\alpha<1/2$, $\eta<\log(3/2)$ and $\varepsilon<1$. For a $D$-dimensional cubic region $A$ with $|A|\le(\frac12-\alpha)\log_2n$, with probability at least $1-\kappa-\exp(-\eta n)$ over $\psi\sim\mathcal E_0$: $\Pr_t[C_\varepsilon(\psi_A(t))=0]>1-9\varepsilon^{-2}2^{-\gamma n+2|A|}$, where $\kappa=3\cdot2^{|A|+1}\varepsilon^{-1}\sqrt{2^D|A|/n}\le Cn^{-\nu}$ with a constant $C$ depending only on $D,\alpha,\nu,\varepsilon$, and $\gamma<(\log(3/2)-\eta)/\log2$.
--
--   Differences from the source:
--   - correction: Pr_t[C_ε(ψ_A(t)) = 0] > 1 − 9ε^{−2}2^{−γn} (Eq. (188)) → Pr_t[C_ε(ψ_A(t)) = 0] > 1 − 9ε^{−2}2^{−γn+2|A|}; reason: the proof concludes with Eq. (192), which carries 2^{2|A|} from Lemma S9 (Eq. (167)) through Theorem S4 (Eqs. (179)-(180)), and then says "combining these gives the stated bound" without removing it; Corollary S7 drops the same factor between Eqs. (203) and (199). The printed bound is not established by the paper. Excluded: nothing — the corrected bound is weaker by the factor 2^{2|A|} ≤ n^{1−2α}, every instance is kept
--   - reading: κ ≤ O(n^{−ν}) → κ = 3·2^{|A|+1}ε^{−1}√(2^D|A|/n) (the proof's value, Eq. (191)) and κ ≤ C n^{−ν} for a constant C > 0 chosen before L, H, A and γ (depending on D, α, ν, η, ε); reason: the O(·) constant is uniform in n; κ is explicit in the proof
--   - reading: local extensive translation-invariant Hamiltonian on a D-dimensional lattice → H = Σ c_P P with c_I = 0, (P1) range r ≥ 1, (P2) with h_min > 0, on the periodic lattice, c_{T^xPT^{−x}} = c_P for every lattice translation x; reason: "local" and "extensive" are (P1) and (P2) of SM p. 4; translations need periodic boundary conditions; (P3) is not stated and not assumed
--   - encoding: D-dimensional cubic region A → a cyclic box {a + w : w ∈ {0, …, s−1}^D}, 1 ≤ s ≤ L; reason: a lattice cube
--   - encoding: C_ε(ψ_A(t)) = 0 → CanPrepare ε ψ_A(t) 0 (within trace distance ε of a product state, ancillas allowed); reason: C_ε(ρ) = 0 iff zero channels suffice
--   - generalization: Pr_t[·] > b, Pr_t the T → ∞ limit → liminf_{T→∞} of the outer-measure fraction of [0, T] is > b (TimeFracLiminfGT); reason: implies the bound on the limit whenever it exists, as the paper asserts
-- source:
--   W. Lee, S. Pilatowsky-Cameo, S. Choi, Sustained growth of quantum circuit complexity in many-body Hamiltonian dynamics, arXiv:2609.26885v2, Corollary S6, SM p. 31 (PDF 40); Eqs. (191)-(192), SM p. 32 (PDF 41)

import Mathlib
import Definitions.hex_37.hex_5a.Def_SustainedComplexity_Qubits
import Definitions.hex_c0.hex_e9.Def_SustainedComplexity_Spectral
import Definitions.hex_b5.hex_04.Def_SustainedComplexity_Circuits
import Definitions.hex_d5.hex_cc.Def_SustainedComplexity_Lattice
set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace SustainedComplexity

open Classical MeasureTheory Filter

/-- **Corollary S6** (random product states have small late-time subsystem complexity),
**corrected**. arXiv:2609.26885v2, Corollary S6, SM p. 31 (PDF 40); correction from its proof,
Eq. (192), SM p. 32 (PDF 41).

Fix `D`, `0 < ν < α < 1/2`, `0 < η < log(3/2)` and `0 < ε < 1`. There is a constant `C > 0` such
that: for every periodic `D`-dimensional lattice of side `L` (`n = L^D`), every local extensive
(range `r ≥ 1`, (P2) with `h_min > 0`, `c_I = 0`) translation-invariant Hamiltonian
`H = ∑ c_P P` with non-degenerate spectral gaps, every `D`-dimensional cubic region `A` with
`|A| ≤ (1/2 − α) log₂ n` and every `γ < (log(3/2) − η)/log 2`, the quantity
`κ = 3 · 2^{|A|+1} ε^{−1} √(2^D |A|/n)` satisfies `κ ≤ C n^{−ν}`, and with probability at least
`1 − κ − exp(−ηn)` over `ψ ∼ E_0`,
`Pr_t[C_ε(ψ_A(t)) = 0] > 1 − 9 ε^{−2} 2^{−γn + 2|A|}`
(the printed Eq. (188) has `2^{−γn}`; the proof gives Eq. (192)). `Pr_t` is the long-time fraction
(its `liminf`). -/
theorem corollary_S6 (D : ℕ) (α ν η ε : ℝ) (hν : 0 < ν) (hνα : ν < α) (hα : α < 1 / 2)
    (hη : 0 < η) (hη' : η < Real.log (3 / 2)) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L r : ℕ) (hmin : ℝ) (c : PauliString (Site D L) → ℝ),
      1 ≤ r → 0 < hmin → Local true r c → Extensive true r hmin c → TranslationInvariant c →
      HasNoResonance 2 (pauliHam c) →
      ∀ A : Finset (Site D L), IsCubicRegion A →
        (A.card : ℝ) ≤ (1 / 2 - α) * Real.logb 2 (Fintype.card (Site D L)) →
      ∀ γ : ℝ, γ < (Real.log (3 / 2) - η) / Real.log 2 →
        3 * (2 : ℝ) ^ (A.card + 1) * ε⁻¹ *
            Real.sqrt ((2 : ℝ) ^ D * A.card / (Fintype.card (Site D L) : ℝ)) ≤
          C * (Fintype.card (Site D L) : ℝ) ^ (-ν) ∧
        1 - 3 * (2 : ℝ) ^ (A.card + 1) * ε⁻¹ *
            Real.sqrt ((2 : ℝ) ^ D * A.card / (Fintype.card (Site D L) : ℝ)) -
            Real.exp (-η * (Fintype.card (Site D L) : ℝ)) ≤
          (ensE0 (Site D L) {w | TimeFracLiminfGT
              (fun t => CanPrepare ε (ptrace A (ketbra (evolveVec (pauliHam c) t (prodVec w)))) 0)
              (1 - 9 * (ε ^ 2)⁻¹ *
                (2 : ℝ) ^ (-γ * (Fintype.card (Site D L) : ℝ) + 2 * A.card))}).toReal := by sorry

end SustainedComplexity
