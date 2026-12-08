-- Prove2me | Theorems.hex_76.hex_33.Thm_HarrowThesis_Resources_lemma_1_9
-- name    : HarrowThesis.Resources.lemma_1_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:19:01.76562+00:00
-- url     : https://prove2.me/theorems/76332b8a-42a9-575f-91d9-49b0267462e5
-- title:
--   Lemma 1.9 (Continuity) (corrected: 4√η for 2√η) — an η-valid protocol on ε-close resources gives ℓ(ε+4√η)-close outputs
-- statement:
--   Let $\mathbf P$ be an elementary protocol (Definition 1.7) for a depth-$\ell$ resource, producing $(\mathcal P:\Omega)$, and let $(\mathcal N:\omega)^\ell$, $(\mathcal A:\omega)^\ell$ be depth-$\ell$ finite resources on the same systems and test states (genuine operations and states, $\Omega$ a state). If $\mathbf P$ is $\eta$-valid on $(\mathcal N:\omega)^\ell$ and $\sum_i\|(\mathcal N_i:\omega_i)-(\mathcal A_i:\omega_i)\|\le\varepsilon$ ($\varepsilon,\eta\ge0$), then
--   $$\|\mathbf P[(\mathcal N:\omega)^\ell]-\mathbf P[(\mathcal A:\omega)^\ell]\|\le\ell(\varepsilon+4\sqrt\eta)$$
--   and $\mathbf P$ is $(\eta+\ell(\varepsilon+4\sqrt\eta))$-valid on $(\mathcal A:\omega)^\ell$.
--
--   Differences from the source:
--   - correction: ‖P[(N : ω)^ℓ] − P[(A : ω)^ℓ]‖ ≤ l(ε + 2√η) and P[(A : ω)^ℓ] is (η + ℓ(ε + 2√η))-valid → ‖P[N] − P[A]‖ ≤ ℓ(ε + 4√η) and P is (η + ℓ(ε + 4√η))-valid on (A : ω)^ℓ; reason: false with 2√η: ℓ = 1, the resource N₁ = id on a qubit relative to ω₁ = |0⟩⟨0|, A₁ = conjugation by Z (so ‖(N : ω) − (A : ω)‖ = 0 = ε), and P sending its relative input with test state Ω = diag(1−p, p) through the resource: P is 2p-valid and ‖P[N] − P[A]‖ = ‖id − Z‖_Ω = 4√(p(1−p)) > 2√(2p) for small p. The proof uses Lemma 1.4(2), whose constant is 4 (see Lemma 1.4); with it the proof gives Σ_i(ε_i + 4√η) ≤ ℓ(ε + 4√η)
--   - reading: "l(ε + 2√η)" in the distance bound and "ℓ" elsewhere → ℓ, the depth (length of the list) throughout; reason: l and ℓ are the same depth; the proof writes ℓ(ε + 2√η)
--   - reading: ‖(N : ω)^ℓ − (A : ω)^ℓ‖ ≤ ε with the distance of Definition 1.6 (minimum over permutations π with ω_j = ω_π(j)) → Σ_i ‖(N_i : ω_i) − (A_i : ω_i)‖ ≤ ε for the common indexing of the two lists; reason: P[(A : ω)^ℓ] uses A in the order P assigns to the indices; with a non-identity matching the claim fails (N = (X, Y), A = (Y, X) on equal slots has distance 0 but P[N] ≠ P[A] in general). Relabelling A by an optimal matching gives this form, which the proof uses (Σ_i ‖A_i − N_i‖_{ω_i})
--   - reading: ε, η (unconstrained) → 0 ≤ ε, 0 ≤ η; reason: they bound distances; with ε < 0 the hypothesis forces distance 0 while the conclusion can become vacuous-false
--   - reading: P η-valid on (N : ω)^ℓ; (N : ω), (A : ω) finite resources; (P : Ω) a finite resource → hypotheses: the operations of both lists are CPTP, their test states and Ω are states; reason: Definition 1.5 requires operations and states; stated as explicit hypotheses because the Lean finite resources carry them as a separate predicate
--   - reading: η-validity ‖P̂_i(Ω) − ω_π(i)‖₁ ≤ η (Definition 1.7), with Ω the test state on A^rel B^rel only → the bound holds for every input state of A′B′ whose restriction to A^rel B^rel is Ω; reason: P_i also acts on the absolute inputs, so P̂_i(Ω) is determined only after fixing an extension of Ω; the book quantifies over extensions in (1.6) and Definition 1.12
--   - encoding: depth-ℓ resource = unordered collection; a protocol selects a permutation π (Definition 1.7); sequences (α_n)_{n≥1}; floors ⌊·⌋ → a list of finite resources; a protocol is built for the list order and Achieves allows any rearrangement L′ ~ L; sequences indexed from n = 0 (α_0 is data, referred to by (1.10) at n = 1 and by zα for zn < 1); Nat.floor and natural-number division; reason: choosing π is choosing the order of use, so the class of protocols is the same; same instances
--   - encoding: finite quantum systems A, B, … with density operators and quantum operations (QQ formalism, all spaces finite, p. 21) → finite types; states = PSD trace-one matrices; joint system AB = product type; operations = completely positive trace-preserving MatrixMap (Schrödinger picture); reason: every finite-dimensional Hilbert space with a basis is ℂ^X for a finite set X; same instances
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Lemma 1.9, p. 31

import Mathlib
import Definitions.hex_7e.hex_50.Def_HarrowThesis_Resources_Protocol

open scoped Matrix ComplexOrder MatrixMap Kronecker

namespace HarrowThesis.Resources

/-- **Lemma 1.9 (Continuity)** (corrected: `4√η` for `2√η`), Harrow, *Applications of coherent classical communication and the Schur transform to quantum
information theory*, arXiv:quant-ph/0512255v1, p. 31. If an elementary
protocol `P` (for the resources in the order of the list of slots `L`, producing `(P : Ω)` with
systems and test state `t`) is `η`-valid on `(N : ω)^ℓ` and `‖(N : ω)^ℓ − (A : ω)^ℓ‖ ≤ ε`, then
`‖P[(N : ω)^ℓ] − P[(A : ω)^ℓ]‖ ≤ ℓ(ε + 4√η)` and `P` is `(η + ℓ(ε + 4√η))`-valid on `(A : ω)^ℓ`;
`ℓ` is the length of `L`. The page prints `2√η`, inherited from Lemma 1.4(2); with `2` the bound
fails (see `DISPROOF.md`). -/
theorem lemma_1_9 {L : List Slot} {t : Slot} (P : Protocol L t) (Nops Aops : OpList L)
    (η ε : ℝ) (hη : 0 ≤ η) (hε : 0 ≤ ε) (hN : Nops.IsValid) (hA : Aops.IsValid)
    (hΩ : IsDensity t.ω) (hP : P.IsValid η Nops) (hNA : Nops.dist Aops ≤ ENNReal.ofReal ε) :
    t.dist (P.eval Nops) (P.eval Aops) ≤
        ENNReal.ofReal ((L.length : ℝ) * (ε + 4 * Real.sqrt η)) ∧
      P.IsValid (η + (L.length : ℝ) * (ε + 4 * Real.sqrt η)) Aops := by sorry

end HarrowThesis.Resources
