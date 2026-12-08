-- Prove2me | Theorems.hex_54.hex_4c.Thm_KeylQIT_GraphCodes_eq_4_27
-- name    : KeylQIT.GraphCodes.eq_4_27
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:18:47.165476+00:00
-- url     : https://prove2.me/theorems/544cd565-ebfd-5e2e-8dcb-ecd51e0e6b85
-- title:
--   Equation (4.27) (Knill–Laflamme condition) — an isometry V is an error correcting code for 𝔈 iff every channel (4.26) with Kraus operators F_j ∈ 𝔈 satisfies ⟨Vψ, F_j*F_k Vφ⟩ = ω(F_j*F_k)⟨ψ, φ⟩
-- statement:
--   Let $\mathcal H\neq 0$ and $\mathcal K$ be finite-dimensional Hilbert spaces, $V:\mathcal H\to\mathcal K$ an isometry, and $\mathfrak E\subset\mathcal B(\mathcal K)$ a linear subspace of error operators. Then $V$ is an error correcting code for $\mathfrak E$ (for every channel $T_*(\rho)=\sum_jF_j\rho F_j^*$ with $F_j\in\mathfrak E$ there is a decoding channel $D$ with $D_*(T_*(V\rho V^*))=\rho$ for all states $\rho$) if and only if for every channel $T_*(\rho)=\sum_jF_j\rho F_j^*$ of the form (4.26), $F_j\in\mathfrak E$, and all indices $j,k$ there is a number $\omega(F_j^*F_k)$ with
--   $$\langle V\psi,F_j^*F_kV\phi\rangle=\omega(F_j^*F_k)\langle\psi,\phi\rangle\qquad(4.27)$$
--   for all $\psi,\phi\in\mathcal H$.
--
--   Differences from the source:
--   - reading: the operators $F_j,F_k$ of (4.27) → the Kraus operators of the channels (4.26), for every such channel; reason: (4.27) uses the indices $j,k$ of the Kraus decomposition (4.26), and with this reading the equivalence is Knill and Laflamme's theorem [103] for every linear subspace $\mathfrak E$. The other reading, (4.27) for all $F,G\in\mathfrak E$, makes the equivalence false for some subspaces, e.g. $\mathfrak E=\operatorname{span}\{|e_1\rangle\langle e_1|\}\subset\mathcal B(\mathbb C^3)$, which supports no channel (4.26).
--   - encoding: channels (unital CP maps, Heisenberg picture) $T$ and $D$ → Kraus families: $F:\mathrm{Fin}\,r\to\mathcal B(\mathcal K)$ with $\sum_jF_j^*F_j=\mathbb 1$, $R:\mathrm{Fin}\,s\to\mathcal B(\mathcal K,\mathcal H)$ with $\sum_iR_i^*R_i=\mathbb 1$, $D_*(\sigma)=\sum_iR_i\sigma R_i^*$; the printed $T(V\rho V^*)$ is read as $T_*(V\rho V^*)$; reason: Kraus form of channels in finite dimension (Corollary 2.3.3); same instances.
--   - encoding: finite-dimensional $\mathcal H,\mathcal K$, states $\rho\in\mathcal S(\mathcal H)$ → `ι → ℂ`, `κ → ℂ` for finite types and density matrices (positive semidefinite, trace one); $\mathcal H\neq0$ (`Nonempty ι`); reason: standing finite-dimension assumption (Subsection 2.1.1). $\mathcal H$ is the Hilbert space of a quantum system and so has states; for $\mathcal H=0$ there are no states and no unital decoding channel $\mathcal B(\mathcal H)\to\mathcal B(\mathcal K)$.
--   - encoding: $\langle\cdot,\cdot\rangle$ → `star x ⬝ᵥ y` (conjugate-linear in the first slot); $\omega$ independent of $\psi,\phi$ → `∃ ω, ∀ ψ φ`; reason: same instances.
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Equation (4.27) (Knill–Laflamme condition), p. 52

import Mathlib
import Definitions.hex_44.hex_3e.Def_KeylQIT_GraphCodes_IsErrorCorrectingCode

namespace KeylQIT.GraphCodes

open Matrix

/-- **Equation (4.27)** (Knill–Laflamme condition; Keyl, arXiv:quant-ph/0202122v1, p. 52):
"An isometry `V : 𝓗 → 𝒦` is called an error correcting code for `𝔈` if for each `T` of the form
(4.26) there is a decoding channel `D : 𝓑(𝓗) → 𝓑(𝒦)` with `D_*(T(VρV^*)) = ρ` for all
`ρ ∈ 𝓢(𝓗)`. By the theory of Knill and Laflamme this is equivalent to the factorization condition
`⟨Vψ, F_j^* F_k Vφ⟩ = ω(F_j^* F_k)⟨ψ, φ⟩` (4.27) where `ω(F_j^* F_k)` is a factor which does not
depend on the arbitrary vectors `ψ, φ ∈ 𝓗`."

For an isometry `V` and an arbitrary linear subspace `𝔈` of error operators: `V` is an error
correcting code for `𝔈` iff for every channel `T_*(ρ) = Σ_j F_j ρ F_j^*` of the form (4.26)
(`F_j ∈ 𝔈`, `Σ_j F_j^* F_j = 𝟙`) and all indices `j, k` there is `ω(F_j^* F_k)` with
`⟨Vψ, F_j^* F_k Vφ⟩ = ω(F_j^* F_k) ⟨ψ, φ⟩` for all `ψ, φ`.

**Formalization Note.** The `F_j, F_k` of (4.27) are the Kraus operators of the channels (4.26)
(the indices are those of (4.26)); the condition is required for every such channel. `𝓗` is
nonzero (`Nonempty ι`): for `𝓗 = 0` there are no states and no unital decoding channel
`𝓑(𝓗) → 𝓑(𝒦)`. -/
theorem eq_4_27 {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] [DecidableEq κ]
    (V : Matrix κ ι ℂ) (hV : Vᴴ * V = 1) (E : Submodule ℂ (Matrix κ κ ℂ)) :
    IsErrorCorrectingCode V E ↔
      ∀ (r : ℕ) (F : Fin r → Matrix κ κ ℂ), (∀ j, F j ∈ E) → ∑ j, (F j)ᴴ * F j = 1 →
        ∀ j k, ∃ ω : ℂ, ∀ ψ φ : ι → ℂ,
          star (V *ᵥ ψ) ⬝ᵥ (((F j)ᴴ * F k) *ᵥ (V *ᵥ φ)) = ω * (star ψ ⬝ᵥ φ) := by sorry

end KeylQIT.GraphCodes
