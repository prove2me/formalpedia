-- Prove2me | Theorems.hex_b5.hex_da.Thm_GaussConstCopies_proposition_6_1
-- name    : GaussConstCopies.proposition_6_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:57:01.962037+00:00
-- url     : https://prove2.me/theorems/b5dae594-4be4-50f0-a080-1b6b388e45ae
-- title:
--   Proposition 6.1 — $\psi\in G^0_m\iff\Lambda|\psi\rangle^{\otimes2}=0\iff p_0(\psi)=1$
-- statement:
--   For every number of bosonic modes $m$ and every pure state $\psi\in H_m$ (no moment assumption), the following are equivalent:
--
--   1. $\psi$ is a pure Gaussian state with zero mean, $\psi\in G^0_m$;
--   2. $\Lambda|\psi\rangle^{\otimes2}=0$, i.e. $\psi\otimes\psi$ lies in the kernel of the closed operator $\Lambda=i\sum_j(a_j\otimes a_j^\dagger-a_j^\dagger\otimes a_j)$;
--   3. $p_0(\psi)=1$, where $P_0$ is the orthogonal projection onto $\ker\Lambda$.
--
--   Differences from the source:
--   - encoding: bosonic H_m = L²(ℝ^m) ≅ F_∨(ℂ^m) → Fock model ℓ²(ℕ^m), ladder operators acting on coefficient functions; reason: the Hermite-basis unitary of p. 12; nothing is truncated
--   - encoding: G⁰_m = {ψ ∝ U_S|0⟩} → Gb0 m: unit ψ with Σ_k (S_jk + i S_{m+j,k}) R_k ψ = 0 for all j, some S ∈ Sp(2m); reason: U_S†|0⟩ is the ray annihilated by U_S† a_j U_S = Σ_k (S_jk + i S_{m+j,k}) R_k/√2 (p. 12: U_S† R U_S = S R)
--   - encoding: ker Λ for the closed operator Λ (domain: graph-norm closure of finite Fock combinations, p. 13) → kerLamB m = {Ψ ∈ ℓ²(ℕ^m × ℕ^m) : ΛΨ = 0 coefficientwise}; reason: Λ preserves total particle number; its closure is the direct sum of the finite sector blocks with maximal domain, whose kernel is exactly this set
--   - encoding: pure states ψ ∈ P(H) → unit vectors ψ (‖ψ‖ = 1); reason: every quantity in the statement is invariant under a global phase, so it depends only on the ray
-- source:
--   Briët, Castro-Silva, Walter, Witteveen, arXiv:2610.06794v2, Proposition 6.1, p. 13

import Definitions.hex_23.hex_f5.Def_GaussConstCopies_Boson
import Definitions.hex_9f.hex_da.Def_GaussConstCopies_TwoCopyTest

namespace GaussConstCopies

/-- **Proposition 6.1** (arXiv:2610.06794v2, Proposition 6.1, p. 13). For every number of bosonic
modes `m` and every pure state `ψ ∈ H_m` (no moment assumption), the following are equivalent:
(i) `ψ ∈ G⁰_m`; (ii) `Λ |ψ⟩^{⊗2} = 0` (`ψ ⊗ ψ` lies in the kernel of the closed operator `Λ`);
(iii) `p₀(ψ) = 1`. -/
theorem proposition_6_1 (m : ℕ) (ψ : FockB m) (hψ : ‖ψ‖ = 1) :
    (ψ ∈ Gb0 m ↔ lamB m (fun x => tensorVec ψ ψ x) = 0) ∧
      (lamB m (fun x => tensorVec ψ ψ x) = 0 ↔ pAcc (P0 m) ψ = 1) := by sorry

end GaussConstCopies
