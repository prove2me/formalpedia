-- Prove2me | Theorems.hex_5e.hex_83.Thm_ApproxHolevo_lemma_III_3
-- name    : ApproxHolevo.lemma_III_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:13:40.844604+00:00
-- url     : https://prove2.me/theorems/5e83eaf2-7efc-5087-b3b8-27ecbd377095
-- title:
--   Lemma III.3: a channel covariant under a unitary 2-design is depolarizing, hence strongly additive with $C=\chi$
-- statement:
--   Let $A\cong B$ be $d$-dimensional systems, $G$ a finite group with a unitary representation $U_A(g)$ on $H_A$ (= $H_B$) that is a unitary 2-design, and $\mathcal N:A\to B$ a quantum channel covariant with respect to $\{(U_A(g),U_A(g))\}$. Then $\mathcal N$ is an $|A|$-dimensional depolarizing channel, $\mathcal N(X)=(1-q)X+q\operatorname{Tr}(X)\pi_A$ for some real $q$; hence its Holevo information is strongly additive, $\chi(\mathcal N\otimes\mathcal M)=\chi(\mathcal N)+\chi(\mathcal M)$ for every quantum channel $\mathcal M:A'\to B'$, and $C(\mathcal N)=\chi(\mathcal N)$.
--
--   Differences from the source:
--   - reading: a group G (with averages 1/|G|) → a finite group G (Fintype); reason: |G| and finite sums over G appear in the statement and its definitions
--   - reading: N is an |A|-dimensional depolarizing channel → ∃ q ∈ ℝ, N(X) = (1 − q)X + q Tr(X) π_A for all X; reason: the proof (p. 18) obtains D_q = (1 − q) id + q Tr(·)π with q not restricted; complete positivity forces q ∈ [0, d²/(d² − 1)]
--   - encoding: the Haar measure dμ(U) on U(H_A) → any probability measure on the matrices that is carried by the unitary group and invariant under left multiplication by unitaries; matrix integrals entrywise; reason: such a measure exists and is unique (the Haar measure)
--   - encoding: A ≅ B, the representation acting on H_A resp. H_B → one finite index type A for input and output, the same representation on both; reason: an isomorphism A ≅ B identifies the two systems
--   - encoding: finite-dimensional systems and quantum channels (linear CPTP maps) → matrices indexed by finite types; channels as maps on matrices with a Kraus form; reason: same objects up to a choice of basis; a Kraus form is equivalent to linear CPTP (Choi)
--   - encoding: C(N) = lim_{n→∞} χ(N^{⊗n})/n (Eq. (7)) → capC N = sup_{n ≥ 1} χ(N^{⊗n})/n; reason: χ is superadditive, so by Fekete the limit exists and equals the supremum
--   - encoding: χ(N) = max over ensembles (Eq. (4)) → real sSup over finite ensembles of mixed states; reason: for a channel the set is nonempty, bounded by log|B| and the maximum is attained, so sup = max
--   - reading: quantum systems A (finite-dimensional Hilbert spaces carrying states) → A nonempty ([Nonempty A]); reason: states exist only for dim H_A ≥ 1; for a 0-dimensional A the statement degenerates (the SDP feasible set is all of ℝ, resp. the channel divergence and χ over an empty set of states are −∞ / 0) and is not the paper's claim
-- source:
--   F. Leditzky, E. Kaur, N. Datta, M. M. Wilde, arXiv:1709.01111v3, Lemma III.3, p. 7

import Definitions.hex_3c.hex_ca.Def_ApproxHolevo_Channels
import Definitions.hex_55.hex_82.Def_ApproxHolevo_Entropic
import Definitions.hex_d0.hex_32.Def_ApproxHolevo_Covariance

set_option autoImplicit false

namespace ApproxHolevo

open Matrix MeasureTheory
open scoped ComplexOrder

/-- **Lemma III.3**, arXiv:1709.01111v3, p. 7. Let `A ≅ B` be `d`-dimensional (`d = |A|`), `G` a
finite group with a unitary representation `U(g)` on `H_A` that is a unitary 2-design, and
`N : A → A` a channel covariant with respect to `{(U(g), U(g))}`. Then `N` is an `|A|`-dimensional
depolarizing channel, `N(X) = (1 − q)X + q Tr(X) π_A` for some real `q`; hence its Holevo
information is strongly additive, `χ(N ⊗ M) = χ(N) + χ(M)` for every channel `M : A' → B'`, and
`C(N) = χ(N)`. -/
theorem lemma_III_3 {G A : Type} [Group G] [Fintype G] [Fintype A] [DecidableEq A] [Nonempty A]
    (U : G →* Matrix.unitaryGroup A ℂ)
    (N : Matrix A A ℂ → Matrix A A ℂ) (hN : IsChannel N)
    (h2 : IsTwoDesign (fun g => (U g : Matrix A A ℂ)))
    (hcov : IsCovariant (fun g => (U g : Matrix A A ℂ)) (fun g => (U g : Matrix A A ℂ)) N) :
    (∃ q : ℝ, ∀ X : Matrix A A ℂ,
      N X = ((1 - q : ℝ) : ℂ) • X + (q : ℂ) • ((X.trace / (Fintype.card A : ℂ)) • 1)) ∧
    (∀ (A' B' : Type) [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
      (M : Matrix A' A' ℂ → Matrix B' B' ℂ), IsChannel M →
        chi (chanTensor N M) = chi N + chi M) ∧
    capC N = chi N := by sorry

end ApproxHolevo
