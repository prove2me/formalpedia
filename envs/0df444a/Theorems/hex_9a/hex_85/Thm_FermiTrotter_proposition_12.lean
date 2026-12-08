-- Prove2me | Theorems.hex_9a.hex_85.Thm_FermiTrotter_proposition_12
-- name    : FermiTrotter.proposition_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:44:41.909594+00:00
-- url     : https://prove2.me/theorems/9a85d9ad-6e7b-5d01-ac74-fb40fbc04c2e
-- title:
--   Proposition 12 — sparse path count $\sum\|P|c_\eta\rangle\|,\ \sum\|P^\dagger|c_\eta\rangle\|=O(\eta d^{p+1})$
-- statement:
--   For every $p\ge1$ there is a constant $C$, depending only on $p$, with the following property. Let $\tau$ be Hermitian, let $V$ be Hermitian, and let every row and column of $\tau$ and $\nu$ have at most $d$ nonzero elements. Then for every $\gamma\in\{0,1\}^{p+1}$ and every configuration $c_\eta$ with $\eta$ electrons, the paths of the expansion (124)–(126) satisfy
--   $$\sum_{\langle j_{p+1},k_{p+1}\rangle}\cdots\sum_{\langle j_1,k_1\rangle}\sum_{P\triangleright(\dots)}\|P|c_\eta\rangle\|\le C\eta d^{p+1}\ (132),\qquad\sum\cdots\sum_{P}\|P^\dagger|c_\eta\rangle\|\le C\eta d^{p+1}\ (133).$$
--
--   Differences from the source:
--   - reading: O(ηd^{p+1}) → ∃ C depending only on p, quantified before n, d, τ, ν, γ and c, with the sums ≤ C η d^{p+1}; reason: O(·) hides a constant depending only on p (the proof gives (2d)^{p+1}(p+1)!/2 paths per occupied starting site)
--   - reading: P ▷ (…): the terms of the expansion of Section 4.2 → the recursive Leibniz expansion with the letter rules (124)–(125) (expand sparseRule), terms with a vanishing Kronecker delta dropped; reason: this is the expansion the proof (134)–(138) counts; the count fails for arbitrary expansions
--   - encoding: configuration c_η with η electrons → any configuration c, with η := |c|; reason: the same set of configurations
--   - reading: "interacting-electronic Hamiltonian" (1), Hermiticity never stated → τ Hermitian and V = Σ ν_{lm}N_lN_m Hermitian (not ν Hermitian); reason: a Hamiltonian is Hermitian; T Hermitian ⇔ τ Hermitian, while V Hermitian is weaker than ν Hermitian, so the weaker condition is assumed
-- source:
--   Su, Huang, Campbell, Nearly tight Trotterization of interacting electrons, arXiv:2012.09194v2, Proposition 12 (p. 31)

import Mathlib
import Definitions.hex_13.hex_b8.Def_RealTsirelson_Fermion
import Definitions.hex_91.hex_87.Def_FermiTrotter_Basic
import Definitions.hex_ed.hex_23.Def_FermiTrotter_Paths

open scoped Matrix ComplexOrder InnerProductSpace

namespace FermiTrotter

/-- **Proposition 12** (sparse path-counting bound, p. 31). For every `p ≥ 1` there is `C`
(depending only on `p`) such that, for every interacting-electronic Hamiltonian (1) (`τ`
Hermitian, `V` Hermitian) whose coefficient matrices `τ`, `ν` have at most `d` nonzero
elements in each row and column, every `γ ∈ {0,1}^{p+1}` and every configuration `c_η` with
`η` electrons, the paths of the expansion (124)–(126) satisfy
`Σ_{⟨j_{p+1},k_{p+1}⟩} ⋯ Σ_{⟨j_1,k_1⟩} Σ_{P ▷ (…)} ‖P|c_η⟩‖ ≤ C η d^{p+1}` (Eq. (132)) and
`Σ_{⟨j_{p+1},k_{p+1}⟩} ⋯ Σ_{⟨j_1,k_1⟩} Σ_{P† ▷ (…)} ‖P†|c_η⟩‖ ≤ C η d^{p+1}` (Eq. (133)). -/
theorem proposition_12 (p : ℕ) (hp : 1 ≤ p) :
    ∃ C : ℝ, ∀ (n d : ℕ) (τ ν : Matrix (Fin n) (Fin n) ℂ),
      τ.IsHermitian → (interaction ν).IsHermitian → IsSparse d τ ν →
      ∀ (γ : Fin (p + 1) → Fin 2) (c : RealTsirelson.Fock n),
        pathSum sparseRule τ ν γ c ≤ C * (weight c : ℝ) * (d : ℝ) ^ (p + 1) ∧
        pathSumAdj sparseRule τ ν γ c ≤ C * (weight c : ℝ) * (d : ℝ) ^ (p + 1) := by sorry

end FermiTrotter
