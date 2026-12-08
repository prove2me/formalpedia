-- Prove2me | Theorems.hex_a2.hex_28.Thm_GaussConstCopies_corollary_5_3
-- name    : GaussConstCopies.corollary_5_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:56:42.76798+00:00
-- url     : https://prove2.me/theorems/a228d804-1f42-5333-974f-4a69a1327f71
-- title:
--   Corollary 5.3 — fermionic Gaussianity test with $2\lceil8\varepsilon^{-2}\ln(1/\delta)\rceil$ copies, two at a time
-- statement:
--   Let $\varepsilon,\delta\in(0,1)$, let $m$ be any number of fermionic modes, and let $n=\lceil8\varepsilon^{-2}\ln(1/\delta)\rceil$. Repeat the two-copy test $P=\mathrm{proj}\ker\Lambda$ on $n$ fresh pairs of copies of $\psi$ and accept iff every round accepts. This is the test $E=P^{\otimes n}$ on $(H_m\otimes H_m)^{\otimes n}$, which uses $2n$ copies, two at a time. Then:
--
--   - $E$ is a test, $0\le E\le I$;
--   - $E$ accepts every fermionic Gaussian state $\psi\in G_m$ with probability $1$;
--   - $E$ accepts every pure state with $F_{G_m}(\psi)^2\le1-\varepsilon^2$ with probability at most $\delta$, i.e. rejects it with probability at least $1-\delta$.
--
--   Differences from the source:
--   - reading: there exists a test that uses O(ε⁻² log(1/δ)) copies → the paper's test E = P^{⊗n} with n = ⌈8 ε⁻² ln(1/δ)⌉ rounds (2n copies); reason: the explicit test and round count of the proof (Corollary 5.3's proof, p. 12; Corollary 6.8 'by the same argument', p. 17), natural log; this implies the O(·) claim
--   - encoding: repeat the measurement on fresh blocks and accept iff every round accepts → any E with IsTensorPowOp A n E, i.e. E = A^{⊗n} on ℓ²(Fin n → block), with input ψ^{⊗kn} = (ψ^{⊗k})^{⊗n}; reason: the acceptance operator of n independent rounds is A^{⊗n}; the identity on elementary tensors determines it
--   - encoding: fermionic Fock space F_∧(ℂ^m) with Majoranas c_1, …, c_{2m} → Jordan–Wigner model ℓ²({0,1}^m) with the published FermiCap.Gaussian.majorana m p, p = 0, …, 2m−1 (c_{2k−1}, c_{2k} ↦ p = 2k−2, 2k−1); reason: the identification of p. 10; 0-based indices only relabel
--   - encoding: G_m = G⁺_m ∪ G⁻_m, the Gaussian-unitary orbits of standard basis states (p. 10) → Gf m: unit vectors U|x⟩, U unitary with U c_j U† = Σ_k R_kj c_k for some R ∈ SO(2m), x ∈ {0,1}^m; reason: the paper's description of G_m; global phases are included because such U are determined only up to a phase
--   - encoding: pure states ψ ∈ P(H) → unit vectors ψ (‖ψ‖ = 1); reason: every quantity in the statement is invariant under a global phase, so it depends only on the ray
-- source:
--   Briët, Castro-Silva, Walter, Witteveen, arXiv:2610.06794v2, Corollary 5.3, p. 12

import Definitions.hex_32.hex_05.Def_GaussConstCopies_Fermion
import Definitions.hex_9f.hex_da.Def_GaussConstCopies_TwoCopyTest

namespace GaussConstCopies

/-- **Corollary 5.3** (arXiv:2610.06794v2, Corollary 5.3, p. 12). For `ε, δ ∈ (0, 1)` and every
`m`, repeating the two-copy test `P = proj(ker Λ)` on `n = ⌈8 ε⁻² ln(1/δ)⌉` fresh pairs of copies
and accepting iff every round accepts (the test `E = P^{⊗n}` on `(H_m ⊗ H_m)^{⊗n}`, i.e. `2n`
copies, acting on two copies at a time) is a test that always accepts fermionic Gaussian states
and accepts with probability at most `δ` (rejects with probability at least `1 − δ`) every pure
state with `F_{G_m}(ψ)² ≤ 1 − ε²`. -/
theorem corollary_5_3 (m : ℕ) (ε δ : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (n : ℕ) (hn : n = ⌈8 / ε ^ 2 * Real.log (1 / δ)⌉₊)
    (E : Ell2 (Fin n → FermiCap.Gaussian.Qubits m × FermiCap.Gaussian.Qubits m) →L[ℂ]
      Ell2 (Fin n → FermiCap.Gaussian.Qubits m × FermiCap.Gaussian.Qubits m))
    (hE : IsTensorPowOp (PF m) n E) :
    IsTest E ∧ (∀ ψ ∈ Gf m, acc E (tpow n (tensorVec ψ ψ)) = 1) ∧
      ∀ ψ : FockF m, ‖ψ‖ = 1 → fid (Gf m) ψ ^ 2 ≤ 1 - ε ^ 2 →
        acc E (tpow n (tensorVec ψ ψ)) ≤ δ := by sorry

end GaussConstCopies
