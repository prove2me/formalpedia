-- Prove2me | Theorems.hex_b4.hex_d4.Thm_DepolGaussian_lemma_IV_4
-- name    : DepolGaussian.lemma_IV_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:50:22.008601+00:00
-- url     : https://prove2.me/theorems/b4d4cac2-6d99-5431-a1f5-4261d3870c60
-- title:
--   Lemma IV.4: cutoff diamond-norm bound between the universal cloner $C_{s\to N}$ and the quantum-limited amplifier $\mathcal A_G$
-- statement:
--   Let $s\le N$, $K\le s$ and $G>1$. For some $0\le\tilde K'\le K$,
--   $$\|C_{s\to N}-\mathcal A_G\|_{\diamond,K}\le2\sqrt{\frac{(\tilde K'+1)(\tilde K'+2)}{(s+2)(s+1-\tilde K')}+G(\tilde K'+1)\Big|\frac1{G-1}\frac{N-s}{s+2}-1\Big|\Big|\frac1G-\frac{s+1}{N+1}\Big|},$$
--   with $C_{s\to N}$ read on inputs in $F_K\subseteq\mathrm{Sym}^s(\mathbb C^2)$ and output in Fock space.
--
--   Differences from the source:
--   - encoding: 'a natural mapping between the Dicke states and the bosonic Fock states has been assumed' (pp. 3-4); cutoff F_K = span{|0⟩,…,|K⟩} → inputs are matrices on Fin (K+1) placed on |D^M_0⟩,…,|D^M_K⟩ (dickeEmbed) or Fock |0⟩,…,|K⟩ (fockEmbed); outputs on Sym^N are read in Fock space by |D^N_j⟩ ↦ |j⟩ (dickeToFock); reason: the paper's identification, used on inputs and outputs alike; the excitation number of |D^n_k⟩ is k
--   - encoding: ‖Φ‖_{⋄,K} = ‖Φ|_{F_K}‖_⋄ (Definition IV.1) → diamondK K Φ = sup over r and X on C^r ⊗ F_K with ‖X‖₁ ≤ 1 of ‖(id ⊗ Φ)(X)‖₁, in [0,∞], unhalved; the output trace norm on C^r ⊗ ℓ²(ℕ) is the sup of the trace norms of finite compressions; reason: the standard diamond norm of the restriction; finite compressions give the trace norm of a trace-class operator; [0,∞] avoids a junk value
--   - reading: G unrestricted beyond the channel range G ≥ 1 → 1 < G; reason: the bound has 1/(G−1); in its use G = (1+η)/(2η) > 1 for η < 1
-- source:
--   arXiv:2609.39747v3, Lemma IV.4, p. 20

import Mathlib
import Definitions.hex_bd.hex_55.Def_DepolGaussian_Operators
import Definitions.hex_04.hex_d9.Def_DepolGaussian_Qubits
import Definitions.hex_a8.hex_4c.Def_DepolGaussian_Bosonic

set_option autoImplicit false

namespace DepolGaussian

/-- Lemma IV.4 (arXiv:2609.39747v3, p. 20). For `s ≤ N`, a cutoff `K ≤ s` and a gain `G > 1`,
the universal cloner `C_{s→N}` (Dicke basis, read in Fock space) and the quantum-limited
amplifier `A_G` satisfy, for some `0 ≤ K̃' ≤ K`,
`‖C_{s→N} − A_G‖_{⋄,K} ≤ 2 √( (K̃'+1)(K̃'+2)/((s+2)(s+1−K̃'))
  + G(K̃'+1) |(1/(G−1))(N−s)/(s+2) − 1| |1/G − (s+1)/(N+1)| )`. -/
theorem lemma_IV_4 (s N K : ℕ) (hsN : s ≤ N) (hK : K ≤ s) (G : ℝ) (hG : 1 < G) :
    ∃ K' : ℕ, K' ≤ K ∧
      diamondK K (fun X => cutDicke K s N (cloner s N) X - cutFock K (amplifier G) X) ≤
        ENNReal.ofReal (2 * Real.sqrt (
          ((K' : ℝ) + 1) * ((K' : ℝ) + 2) / (((s : ℝ) + 2) * ((s : ℝ) + 1 - K')) +
            G * ((K' : ℝ) + 1) * |1 / (G - 1) * (((N : ℝ) - s) / ((s : ℝ) + 2)) - 1| *
              |1 / G - ((s : ℝ) + 1) / ((N : ℝ) + 1)|)) := by sorry

end DepolGaussian
