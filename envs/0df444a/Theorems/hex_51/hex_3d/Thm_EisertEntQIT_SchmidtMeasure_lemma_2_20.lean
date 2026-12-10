-- Prove2me | Theorems.hex_51.hex_3d.Thm_EisertEntQIT_SchmidtMeasure_lemma_2_20
-- name    : EisertEntQIT.SchmidtMeasure.lemma_2_20
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:08:34.315743+00:00
-- url     : https://prove2.me/theorems/513da552-0ee1-502c-99bb-6456d66447c9
-- title:
--   Lemma 2.20 (corrected: $=E_S(\psi^{\otimes m})\le mE_S(\psi)$, equality $mE_S(\psi)$ for $N\le2$) — fully separable factors do not change $E_S$
-- statement:
--   Let $\sigma$ be a fully separable state and $|\psi\rangle\langle\psi|$ a pure state ($\psi$ a unit vector) of $N$-partite systems held by the same parties. Then for all $n,m\in\mathbb N$
--   $$E_S(\sigma^{\otimes n}\otimes|\psi\rangle\langle\psi|^{\otimes m})=E_S(|\psi\rangle\langle\psi|^{\otimes m})\le m\,E_S(|\psi\rangle\langle\psi|),$$
--   and if $N\le2$, $E_S(\sigma^{\otimes n}\otimes|\psi\rangle\langle\psi|^{\otimes m})=m\,E_S(|\psi\rangle\langle\psi|)$.
--
--   Differences from the source:
--   - correction: E_S(σ^{⊗n} ⊗ |ψ⟩⟨ψ|^{⊗m}) = m E_S(|ψ⟩⟨ψ|) for every N → = E_S(|ψ⟩⟨ψ|^{⊗m}) ≤ m E_S(|ψ⟩⟨ψ|) for every N, and = m E_S(|ψ⟩⟨ψ|) when N ≤ 2; reason: false as printed for N = 3: take any fully separable σ, ψ = W, m = 2; then E_S(σ^{⊗n} ⊗ W^{⊗2}) = E_S(W^{⊗2}) = log₂ 7 < 2 log₂ 3 (tensor rank of W ⊗ W is 7, Yu, Chitambar, Guo, Duan, Phys. Rev. A 81, 014301 (2010)); the source proof ("follows immediately from the definition", p. 46) rests on Lemma 2.19
--   - generalization: σ, ψ states on the same H → states on possibly different N-partite systems (local bases ι k and ι′ k); reason: taking ι′ = ι gives the book's statement
--   - generalization: m = 1, 2, … → all m ∈ ℕ, including m = 0; reason: m ≥ 1 are instances; at m = 0 all three sides are 0 because σ^{⊗n} is fully separable
--   - encoding: σ ∈ S(H) a fully separable state → IsFullySeparable σ; reason: a fully separable decomposition (2.133) with probability weights and unit vectors already makes σ a state
--   - encoding: states of quantum systems held by the same parties → the grouped tensor product: party k holds the k-th factor of every system (local basis ι k × ι′ k, resp. Fin n → ι k); reason: this is the book's meaning of "held by the same parties" (p. 47); the result is again an N-partite system
--   - reading: E_S(σ) = min Σ_i λ_i E_S(|ψ_i⟩⟨ψ_i|) over decompositions (2.132) (Eq. (2.131)) → E_S(σ) = sInf of the same value set over finite pure-state decompositions; reason: the book writes min; the definition takes the infimum without asserting attainment, which equals the minimum whenever it exists
--   - generalization: the N-partite system of §2.3 with N ≥ 2 parties (multi-partite; k-splits with k = 2, …, N, pp. 43-44) → every N ∈ ℕ, including N = 0 and N = 1; reason: the N ≥ 2 instances are the book's statement; for N ≤ 1 every vector is a product vector, so every Schmidt measure involved is 0
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Lemma 2.20, p. 47

import Mathlib
import Definitions.hex_e2.hex_1c.Def_EisertEntQIT_SchmidtMeasure_Basic
import Definitions.hex_bb.hex_bc.Def_EisertEntQIT_SchmidtMeasure_TensorProducts

open Matrix
open scoped ComplexOrder

namespace EisertEntQIT.SchmidtMeasure

/-- **Lemma 2.20** (p. 47), corrected. Let `σ` be a fully separable state and `|ψ⟩⟨ψ|` a pure
state of `N`-partite systems (held by the same parties). Then for all `n, m`,
`E_S(σ^{⊗n} ⊗ |ψ⟩⟨ψ|^{⊗m}) = E_S(|ψ⟩⟨ψ|^{⊗m}) ≤ m E_S(|ψ⟩⟨ψ|)`, and
`E_S(σ^{⊗n} ⊗ |ψ⟩⟨ψ|^{⊗m}) = m E_S(|ψ⟩⟨ψ|)` when `N ≤ 2`. (The printed equality with
`m E_S(|ψ⟩⟨ψ|)` fails for `N = 3`, `ψ = W`, `m = 2`.) -/
theorem lemma_2_20 {N : ℕ} {ι ι' : Fin N → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    [∀ k, Fintype (ι' k)] [∀ k, DecidableEq (ι' k)]
    (σ : Op ι) (hσ : IsFullySeparable σ) (ψ : Vec ι') (hψ : IsUnitVec ψ) (n m : ℕ) :
    schmidtMeasure (groupedKron (tensorPow σ n) (tensorPow (proj ψ) m)) =
        schmidtMeasure (tensorPow (proj ψ) m) ∧
      schmidtMeasure (tensorPow (proj ψ) m) ≤ m * schmidtMeasure (proj ψ) ∧
      (N ≤ 2 →
        schmidtMeasure (groupedKron (tensorPow σ n) (tensorPow (proj ψ) m)) =
          m * schmidtMeasure (proj ψ)) := by sorry

end EisertEntQIT.SchmidtMeasure
