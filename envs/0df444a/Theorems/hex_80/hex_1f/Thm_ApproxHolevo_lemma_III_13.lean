-- Prove2me | Theorems.hex_80.hex_1f.Thm_ApproxHolevo_lemma_III_13
-- name    : ApproxHolevo.lemma_III_13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:15:28.388271+00:00
-- url     : https://prove2.me/theorems/801f053c-1b79-5610-9607-e2391f88b08a
-- title:
--   Lemma III.13: for $|B||E|\le6$, $\mathrm{Had}_{\deg}(\mathcal N)$ is the optimal value of the SDP (16)
-- statement:
--   Let $\mathcal N:A\to B$ be a quantum channel with environment $E$, i.e. $\mathcal N=\operatorname{Tr}_E(V\cdot V^\dagger)$ for an isometry $V:A\to B\otimes E$, with complementary channel $\mathcal N^c=\operatorname{Tr}_B(V\cdot V^\dagger)$. If $|B||E|\le6$, then $\mathrm{Had}_{\deg}(\mathcal N)$ is the solution of the SDP (16): minimize $\mu$ subject to $\operatorname{Tr}_EZ_{AE}\le\mu1_A$, $Z_{AE}\ge\mathcal N_{AE}-\mathcal J(\mathcal D\circ\mathcal N)$, $Z_{AE}\ge0$, $D_{BE}\ge0$, $\operatorname{Tr}_ED_{BE}=1_B$, $D_{BE}^{T_E}\ge0$, where $\mathcal J$ is the Choi isomorphism, $D_{BE}=\mathcal J(\mathcal D)$ and $\mathcal N_{AE}=\mathcal J(\mathcal N^c)$.
--
--   Differences from the source:
--   - reading: N_{AE} in (16) → the Choi operator of the complementary channel N^c; reason: (16) compares N^c with D ∘ N, as in Definition III.12
--   - reading: "is the solution to the SDP" → IsLeast: Had_deg(N) is feasible and a lower bound of the feasible μ; reason: the solution of a minimization is its attained optimal value
--   - encoding: a channel N with environment E → N given by its Stinespring isometry V : A → B ⊗ E (N = Tr_E(V·V†), N^c = Tr_B(V·V†)); D ∘ N with D the map whose Choi operator is D_{BE}; reason: Had_deg and |E| refer to a fixed dilation (Definition III.12)
--   - encoding: Loewner inequalities X ≤ Y → Y − X positive semidefinite; reason: definition of the Loewner order
--   - encoding: finite-dimensional systems and quantum channels (linear CPTP maps) → matrices indexed by finite types; channels as maps on matrices with a Kraus form; reason: same objects up to a choice of basis; a Kraus form is equivalent to linear CPTP (Choi)
--   - encoding: ‖Φ‖⋄ = max over X_{A′A} of ‖(id ⊗ Φ)X‖₁/‖X‖₁ → real sSup of the ratios over nonzero X with reference A′ = A, unhalved; reason: for a linear map the ratios are bounded and the maximum is attained
--   - reading: quantum systems A (finite-dimensional Hilbert spaces carrying states) → A nonempty ([Nonempty A]); reason: states exist only for dim H_A ≥ 1; for a 0-dimensional A the statement degenerates (the SDP feasible set is all of ℝ, resp. the channel divergence and χ over an empty set of states are −∞ / 0) and is not the paper's claim
-- source:
--   F. Leditzky, E. Kaur, N. Datta, M. M. Wilde, arXiv:1709.01111v3, Lemma III.13, p. 10

import Definitions.hex_3c.hex_ca.Def_ApproxHolevo_Channels
import Definitions.hex_5a.hex_c8.Def_ApproxHolevo_EBHadamard

set_option autoImplicit false

namespace ApproxHolevo

open Matrix MeasureTheory
open scoped ComplexOrder

/-- **Lemma III.13**, arXiv:1709.01111v3, p. 10. Let `N = Tr_E(V · V†) : A → B` be a channel with
environment `E` (Stinespring isometry `V : A → B ⊗ E`, complementary channel
`N^c = Tr_B(V · V†)`). If `|B||E| ≤ 6`, then `Had_deg(N)` is the solution (the attained minimum)
of the SDP (16): minimize `μ` subject to `Tr_E Z_{AE} ≤ μ 1_A`,
`Z_{AE} ≥ N_{AE} − J(D ∘ N)`, `Z_{AE} ≥ 0`, `D_{BE} ≥ 0`, `Tr_E D_{BE} = 1_B`,
`D_{BE}^{T_E} ≥ 0`, with `N_{AE} = J(N^c)` and `J` the Choi isomorphism (`D_{BE} = J(D)`). -/
theorem lemma_III_13 {A B E : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] (V : Matrix (B × E) A ℂ) (hV : IsIsometry V)
    (hdim : Fintype.card B * Fintype.card E ≤ 6) :
    IsLeast {μ : ℝ | ∃ (Z : Matrix (A × E) (A × E) ℂ) (D : Matrix (B × E) (B × E) ℂ),
        ((μ : ℂ) • (1 : Matrix A A ℂ) - ptraceR Z).PosSemidef ∧
        (Z - (choi (complMap V) - choi (choiToMap D ∘ stineMap V))).PosSemidef ∧
        Z.PosSemidef ∧ D.PosSemidef ∧ ptraceR D = 1 ∧ (ptransR D).PosSemidef}
      (hadDegParam V) := by sorry

end ApproxHolevo
