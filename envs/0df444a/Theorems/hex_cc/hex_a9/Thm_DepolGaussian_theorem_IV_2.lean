-- Prove2me | Theorems.hex_cc.hex_a9.Thm_DepolGaussian_theorem_IV_2
-- name    : DepolGaussian.theorem_IV_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:50:29.06837+00:00
-- url     : https://prove2.me/theorems/cca95188-f339-5afc-b648-f7f0f6e767d3
-- title:
--   Theorem IV.2: for a fixed ratio $q=N/M\in(0,1)$, $\|\Phi^\eta_{M\to N}-\mathcal A_{\frac{1+\eta}{2\eta}}\circ\mathcal L_{\frac{2\eta}{1+\eta}\frac NM}\|_{\diamond,K}\le\varepsilon_{M,K,q}\to0$
-- statement:
--   Fix $0<\eta<1$, an excitation cutoff $K$ and a ratio $0<q<1$. There are $\varepsilon_{M,K,q}$ with $\varepsilon_{M,K,q}\to0$ as $M\to\infty$ such that for every $M\ge K$ and every sector $N\equiv M\pmod 2$ with $N/M=q$,
--   $$\Big\|\Phi^\eta_{M\to N}-\mathcal A_{\frac{1+\eta}{2\eta}}\circ\mathcal L_{\frac{2\eta}{1+\eta}\frac NM}\Big\|_{\diamond,K}\le\varepsilon_{M,K,q}.$$
--
--   Differences from the source:
--   - encoding: Φ^η_{M→N} defined through the Schur–Weyl block of (7) via an unspecified identification Q_{M,N} ≅ Sym^N(C²) → condChannel: Φ^η_{M→N}(X) = (m_{M,N}/p_N) J_N† D_η^{⊗M}(X) J_N with the equivariant copy J_N φ = φ ⊗ |Ψ⁻⟩^{⊗(M−N)/2} of Q_{M,N}; reason: J_N is GL(2)-equivariant (g^{⊗M}J_N = det(g)^{(M−N)/2} J_N S_N(g)), so by Schur's lemma this is the normalized block of (7) for every equivariant identification; Theorem 1 asserts the block decomposition with it
--   - encoding: 'a natural mapping between the Dicke states and the bosonic Fock states has been assumed' (pp. 3-4); cutoff F_K = span{|0⟩,…,|K⟩} → inputs are matrices on Fin (K+1) placed on |D^M_0⟩,…,|D^M_K⟩ (dickeEmbed) or Fock |0⟩,…,|K⟩ (fockEmbed); outputs on Sym^N are read in Fock space by |D^N_j⟩ ↦ |j⟩ (dickeToFock); reason: the paper's identification, used on inputs and outputs alike; the excitation number of |D^n_k⟩ is k
--   - encoding: ‖Φ‖_{⋄,K} = ‖Φ|_{F_K}‖_⋄ (Definition IV.1) → diamondK K Φ = sup over r and X on C^r ⊗ F_K with ‖X‖₁ ≤ 1 of ‖(id ⊗ Φ)(X)‖₁, in [0,∞], unhalved; the output trace norm on C^r ⊗ ℓ²(ℕ) is the sup of the trace norms of finite compressions; reason: the standard diamond norm of the restriction; finite compressions give the trace norm of a trace-class operator; [0,∞] avoids a junk value
--   - reading: η not restricted in the statement (standing η ∈ [0,1], p. 9) → 0 < η < 1; reason: the proof (p. 23 cases 1/2 ≤ η < 1 and 0 < η ≤ 1/2, Lemma IV.5's δ < min{η,1−η}) and G = (1+η)/(2η), 1/(1−η) need 0 < η < 1; η = 0 makes G undefined
--   - encoding: 'a fixed ratio q = N/M' and ε_{M,K,q} → 0 as M → ∞ → ∃ ε : ℕ → ℝ tending to 0 with the bound for every M ≥ K and every sector N with (N:ℝ) = q·M; reason: for fixed K, q the bound is a sequence in M; only M with qM a sector index occur, as in the paper (vacuous for irrational q)
-- source:
--   arXiv:2609.39747v3, Theorem IV.2, p. 17

import Mathlib
import Definitions.hex_bd.hex_55.Def_DepolGaussian_Operators
import Definitions.hex_04.hex_d9.Def_DepolGaussian_Qubits
import Definitions.hex_a8.hex_4c.Def_DepolGaussian_Bosonic

set_option autoImplicit false

open Filter Topology

namespace DepolGaussian

/-- Theorem IV.2 (arXiv:2609.39747v3, p. 17). Fix `η ∈ (0,1)`, an excitation cutoff `K` and a
ratio `0 < q < 1`. There are `ε_{M,K,q} → 0` (`M → ∞`) such that for all `M ≥ K` and every
sector `N` of `M` with `N/M = q`,
`‖Φ^η_{M→N} − A_{(1+η)/(2η)} ∘ L_{(2η/(1+η))(N/M)}‖_{⋄,K} ≤ ε_{M,K,q}`
(conditional channel in the Dicke basis, read in Fock space via `|D^n_k⟩ ↦ |k⟩`). -/
theorem theorem_IV_2 (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) (K : ℕ) (q : ℝ) (hq0 : 0 < q)
    (hq1 : q < 1) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ M N : ℕ, K ≤ M → N % 2 = M % 2 → (N : ℝ) = q * M →
        diamondK K (fun X => cutDicke K M N (condChannel η M N) X -
            cutFock K (attOf η ((N : ℝ) / M)) X) ≤ ENNReal.ofReal (ε M) := by sorry

end DepolGaussian
