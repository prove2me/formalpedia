-- Prove2me | Theorems.hex_8d.hex_1c.Thm_LindbladTolerant_Testing_PROT_estimator_effect
-- name    : LindbladTolerant.Testing.PROT.estimator_effect
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:31:54.636625+00:00
-- url     : https://prove2.me/theorems/8d1c2df5-ffcf-536b-aafb-564682c7328e
-- title:
--   The copy estimator of Theorem 4.3 is a POVM on $C$ copies
-- statement:
--   This lemma shows that the estimator of Theorem 4.3 is realized by a measurement on $C=m+N+2s$ copies of a two-register state. Here $m,N,s$ are the discovery, record and swap batch sizes.
--
--   Let $\delta$ be the accuracy parameter and $\mathcal A\subseteq\mathbb R$ an event. There is an effect $0\preceq E_{\mathcal A}\preceq I$ on $(SR)^{\otimes C}$ such that for every Hermitian $\sigma$ on $SR$
--
--   $$\operatorname{Tr}\big[E_{\mathcal A}\,\sigma^{\otimes C}\big]=\sum_{x}\mathbf 1[\widehat{F}(x)\in\mathcal A]\,w_\sigma(x),\qquad \operatorname{Tr}\big[(I-E_{\mathcal A})\,\sigma^{\otimes C}\big]=\sum_{x}\mathbf 1[\widehat{F}(x)\notin\mathcal A]\,w_\sigma(x).$$
--
--   Here $x$ ranges over estimator samples, and the weight $w_\sigma(x)$ is the product of three kinds of factors:
--
--   1. Bell-basis probabilities on the first $m$ copies;
--   2. randomized product-Pauli record probabilities on the reference marginals of the next $N$ copies, restricted to the support discovered in the Bell stage;
--   3. SWAP-test probabilities on the last $s$ pairs of copies.
--
--   The value $\widehat F(x)$ is the clamped estimator of Theorem 4.3.
--
--   The effect is $E_{\mathcal A}=\sum_{x:\widehat F(x)\in\mathcal A}E_x$, where $E_x$ is the tensor product of the Bell projector, the record effects $3^{-|s|}(I\otimes\prod_{i\in s}\tfrac{I\pm P_i}{2})$ and the SWAP projectors $\tfrac{I\pm\mathrm{SWAP}}2$. The $E_x$ form a POVM, by completeness of the Bell basis and of the randomized Pauli measurements. This makes `estimatorProbability` the Born law of a physical measurement on $C$ copies.
--
--   **Formalization Note** $\sigma^{\otimes C}$ is written entrywise as $\prod_c\sigma_{i_cj_c}$ over `Fin (copyCount k delta)`. The right-hand sides are `estimatorProbability sigma k delta event` and its complement.
-- source:
--   Bao–Cai–Shang, Optimal Tolerant Testing of Lindbladian Dissipation, STOC 2027 #238, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/238.pdf, Section 4 (Lemmas 4.1, 4.2, proof of Theorem 4.3, pp.19-23)

import Definitions.hex_b1.hex_c5.Def_LindbladTolerant_Testing_estimator

set_option autoImplicit false
open scoped ComplexOrder Matrix BigOperators

namespace LindbladTolerant.Testing.PROT

theorem estimator_effect {n k : ℕ} (delta : ℝ) (event : ℝ → Prop) :
    ∃ E : Op (Fin (copyCount k delta) → Qubits n × Qubits n),
      E.PosSemidef ∧ (1 - E).PosSemidef ∧
      ∀ sigma : Op (Qubits n × Qubits n), sigma.IsHermitian →
        (E * Matrix.of (fun (i j : Fin (copyCount k delta) → Qubits n × Qubits n) =>
          ∏ c, sigma (i c) (j c))).trace.re =
            estimatorProbability sigma k delta event ∧
        ((1 - E) * Matrix.of (fun (i j : Fin (copyCount k delta) → Qubits n × Qubits n) =>
          ∏ c, sigma (i c) (j c))).trace.re =
            estimatorProbability sigma k delta (fun h => ¬ event h) := by sorry

end LindbladTolerant.Testing.PROT
