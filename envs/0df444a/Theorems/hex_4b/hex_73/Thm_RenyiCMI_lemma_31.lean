-- Prove2me | Theorems.hex_4b.hex_73.Thm_RenyiCMI_lemma_31
-- name    : RenyiCMI.lemma_31
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:50:34.207197+00:00
-- url     : https://prove2.me/theorems/4b73d357-de6e-5a4a-86c9-5b76a9d1f161
-- title:
--   Lemma 31: transpose trick and Schmidt symmetry for pure bipartite states (7.3)-(7.5)
-- statement:
--   For orthonormal bases $\{|j\rangle_A\}$, $\{|j\rangle_B\}$ and $|\Gamma\rangle_{AB}=\sum_j|j\rangle_A|j\rangle_B$, every Hermitian $M_A$ satisfies $(M_A\otimes I_B)|\Gamma\rangle=(I_A\otimes M_B^T)|\Gamma\rangle$ (7.3), the transpose taken in those bases. For every bipartite pure state $\psi_{AB}$: $\psi_A|\psi\rangle=\psi_B|\psi\rangle$ (7.4); $\psi$ has a Schmidt decomposition $\sum_js_j|e_j\rangle|f_j\rangle$; and for every Schmidt decomposition and every Hermitian $M_A$, $\langle\psi|M_A\otimes I_B|\psi\rangle=\langle\psi|I_A\otimes M_B^T|\psi\rangle$ (7.5) with $M_B^T=\sum_{j,k}\langle e_k|M|e_j\rangle|f_j\rangle\langle f_k|$ (transpose with respect to the Schmidt basis).
--
--   Differences from the source:
--   - encoding: vectors, |Γ⟩, ψ_A, ψ_B and the transpose with respect to a pair of bases → functions X → ℂ, Σ_j kronVec (e j) (f j), pureMargL/pureMargR, transposeWrt e f M = Σ_{j,k} ⟨e_k|M e_j⟩ |f_j⟩⟨f_k|; full bases as orthonormal families of cardinality dim; reason: same objects
--   - reading: "the transpose is with respect to the Schmidt basis" (identifying |j⟩_A ↦ |j⟩_B) → existence of a Schmidt decomposition, and (7.5) for every Schmidt decomposition (orthonormal families of the Schmidt rank, positive coefficients); reason: the Schmidt basis is not unique; the identity holds for each choice, and identifies H_A and H_B only on the Schmidt supports, which suffices for (7.5)
-- source:
--   M. Berta, K. P. Seshadreesan, M. M. Wilde, Rényi generalizations of the conditional quantum mutual information, arXiv:1403.6102v6, Lemma 31, p. 26 (PDF 26)

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_15.hex_c5.Def_MomentPolytopes_QuantumFunctionals_RelativeEntropy
import Definitions.hex_3d.hex_33.Def_RenyiCMI_Basic
import Definitions.hex_dd.hex_4b.Def_RenyiCMI_Core
import Definitions.hex_9b.hex_f3.Def_RenyiCMI_Optimized

namespace RenyiCMI

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

/-- **Lemma 31** (arXiv:1403.6102v6, p. 26, Eqs. (7.3)-(7.5)). (7.3) For orthonormal bases
`{|j⟩_A}`, `{|j⟩_B}` and `|Γ⟩ = Σ_j |j⟩_A|j⟩_B`, `(M_A ⊗ I_B)|Γ⟩ = (I_A ⊗ M_B^T)|Γ⟩` for every
Hermitian `M_A` (transpose with respect to those bases). For a bipartite pure state `ψ_AB`:
(7.4) `ψ_A|ψ⟩ = ψ_B|ψ⟩`; and `ψ` has a Schmidt decomposition, and for every Schmidt decomposition and
every Hermitian `M_A`, (7.5) `⟨ψ|M_A ⊗ I_B|ψ⟩ = ⟨ψ|I_A ⊗ M_B^T|ψ⟩` with the transpose taken with respect
to the Schmidt basis. -/
theorem lemma_31 {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] :
    (∀ (J : Type) [Fintype J] [DecidableEq J] (e : J → X → ℂ) (f : J → Y → ℂ),
      IsOrthonormalFam e → IsOrthonormalFam f → Fintype.card J = Fintype.card X →
      Fintype.card J = Fintype.card Y → ∀ M : Matrix X X ℂ, M.IsHermitian →
        (M ⊗ₖ (1 : Matrix Y Y ℂ)) *ᵥ (∑ j, kronVec (e j) (f j)) =
          ((1 : Matrix X X ℂ) ⊗ₖ transposeWrt e f M) *ᵥ (∑ j, kronVec (e j) (f j))) ∧
    (∀ ψ : X × Y → ℂ, IsUnitVec ψ →
      (pureMargL ψ ⊗ₖ (1 : Matrix Y Y ℂ)) *ᵥ ψ = ((1 : Matrix X X ℂ) ⊗ₖ pureMargR ψ) *ᵥ ψ ∧
      (∃ (n : ℕ) (e : Fin n → X → ℂ) (f : Fin n → Y → ℂ) (s : Fin n → ℝ),
        IsSchmidtDecomp ψ e f s) ∧
      ∀ (n : ℕ) (e : Fin n → X → ℂ) (f : Fin n → Y → ℂ) (s : Fin n → ℝ),
        IsSchmidtDecomp ψ e f s → ∀ M : Matrix X X ℂ, M.IsHermitian →
          star ψ ⬝ᵥ ((M ⊗ₖ (1 : Matrix Y Y ℂ)) *ᵥ ψ) =
            star ψ ⬝ᵥ (((1 : Matrix X X ℂ) ⊗ₖ transposeWrt e f M) *ᵥ ψ)) := by sorry

end RenyiCMI
