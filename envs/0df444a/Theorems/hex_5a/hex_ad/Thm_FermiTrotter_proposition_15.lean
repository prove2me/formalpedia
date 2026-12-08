-- Prove2me | Theorems.hex_5a.hex_ad.Thm_FermiTrotter_proposition_15
-- name    : FermiTrotter.proposition_15
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:44:46.333563+00:00
-- url     : https://prove2.me/theorems/5aad76d0-958c-5471-b34a-2a997faab876
-- title:
--   Proposition 15 (corrected: last term of (189) is $-\delta_{l,j_x}\delta_{m,j_x}A^\dagger_{j_x}$) — non-sparse path count $O(n^{|\gamma|}\eta^{p+2-|\gamma|})$
-- statement:
--   For every $p\ge1$ there is a constant $C$, depending only on $p$, with the following property. Let $H$ be an interacting-electronic Hamiltonian ($\tau$ Hermitian, $V$ Hermitian) on $n$ spin orbitals. Then for every $\gamma\in\{0,1\}^{p+1}$ and every configuration $c_\eta$ with $\eta$ electrons, the paths of the expansion with the Appendix B rules (188)–(190) satisfy
--   $$\sum_{\langle j_{p+1},k_{p+1}\rangle}\cdots\sum_{\langle j_1,k_1\rangle}\sum_{P}\|P|c_\eta\rangle\|\le Cn^{|\gamma|}\eta^{p+2-|\gamma|}\ (191),\qquad\sum\cdots\sum_P\|P^\dagger|c_\eta\rangle\|\le Cn^{|\gamma|}\eta^{p+2-|\gamma|}\ (192).$$
--
--   Differences from the source:
--   - correction: (189): [N_lN_m, A†_{j_x}] = δ_{m,j_x}N_lA†_{j_x} + δ_{l,j_x}N_mA†_{j_x} − δ_{l,k_x}δ_{m,k_x}A†_{j_x} → last term −δ_{l,j_x}δ_{m,j_x}A†_{j_x}; reason: typo: by Proposition 2, [N_lN_m, A†_j] = δ_{m,j}N_lA†_j + δ_{l,j}A†_jN_m and A†_jN_m = N_mA†_j − δ_{m,j}A†_j, so the correction term is −δ_{l,j}δ_{m,j}A†_j; with the printed k_x the relation fails (e.g. l = m = j_x ≠ k_x gives 2N_lA†_{j_x} ≠ [N_lN_l, A†_{j_x}] = N_lA†_{j_x})
--   - reading: O(n^{|γ|}η^{p+2−|γ|}) → ∃ C depending only on p, quantified before n, τ, ν, γ and c; reason: O(·) hides a constant depending only on p (proof: 3^{q−1}q! n^{…}η^{…} per starting site)
--   - reading: P ▷ (…) in Appendix B → the recursive Leibniz expansion with the rules (188)–(190) (expand appBRule), terms with a vanishing Kronecker delta dropped; reason: the expansion the proof (193) counts
--   - encoding: configuration c_η with η electrons → any configuration c, with η := |c|; reason: the same set of configurations
--   - reading: "interacting-electronic Hamiltonian" (1), Hermiticity never stated → τ Hermitian and V = Σ ν_{lm}N_lN_m Hermitian (not ν Hermitian); reason: a Hamiltonian is Hermitian; T Hermitian ⇔ τ Hermitian, while V Hermitian is weaker than ν Hermitian, so the weaker condition is assumed
-- source:
--   Su, Huang, Campbell, Nearly tight Trotterization of interacting electrons, arXiv:2012.09194v2, Proposition 15 (p. 43)

import Mathlib
import Definitions.hex_13.hex_b8.Def_RealTsirelson_Fermion
import Definitions.hex_91.hex_87.Def_FermiTrotter_Basic
import Definitions.hex_ed.hex_23.Def_FermiTrotter_Paths

open scoped Matrix ComplexOrder InnerProductSpace

namespace FermiTrotter

/-- **Proposition 15** (non-sparse path-counting bound, Appendix B, p. 43). For every `p ≥ 1`
there is `C` (depending only on `p`) such that, for every interacting-electronic Hamiltonian
(1) (`τ` Hermitian, `V` Hermitian) on `n` spin orbitals, every `γ ∈ {0,1}^{p+1}` and every
configuration `c_η` with `η` electrons, the paths of the expansion with the rules
(188)–(190) satisfy
`Σ_{⟨j_{p+1},k_{p+1}⟩} ⋯ Σ_{⟨j_1,k_1⟩} Σ_{P ▷ (…)} ‖P|c_η⟩‖ ≤ C n^{|γ|} η^{p+2−|γ|}` (Eq. (191)) and
`Σ_{⟨j_{p+1},k_{p+1}⟩} ⋯ Σ_{⟨j_1,k_1⟩} Σ_{P† ▷ (…)} ‖P†|c_η⟩‖ ≤ C n^{|γ|} η^{p+2−|γ|}` (Eq. (192)). -/
theorem proposition_15 (p : ℕ) (hp : 1 ≤ p) :
    ∃ C : ℝ, ∀ (n : ℕ) (τ ν : Matrix (Fin n) (Fin n) ℂ),
      τ.IsHermitian → (interaction ν).IsHermitian →
      ∀ (γ : Fin (p + 1) → Fin 2) (c : RealTsirelson.Fock n),
        pathSum appBRule τ ν γ c ≤
            C * (n : ℝ) ^ gammaWeight γ * (weight c : ℝ) ^ (p + 2 - gammaWeight γ) ∧
        pathSumAdj appBRule τ ν γ c ≤
            C * (n : ℝ) ^ gammaWeight γ * (weight c : ℝ) ^ (p + 2 - gammaWeight γ) := by sorry

end FermiTrotter
