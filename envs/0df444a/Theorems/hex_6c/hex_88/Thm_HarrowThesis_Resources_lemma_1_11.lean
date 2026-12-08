-- Prove2me | Theorems.hex_6c.hex_88.Thm_HarrowThesis_Resources_lemma_1_11
-- name    : HarrowThesis.Resources.lemma_1_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:24:44.167824+00:00
-- url     : https://prove2.me/theorems/6c88fc36-1c08-5bf4-9c41-8d39783c3a18
-- title:
--   Lemma 1.11 — d² shared random labels absolutize the τ-relative quantum, coherent and classical d-dimensional channels exactly
-- statement:
--   Let $d\ge0$ and let $\mathcal N:A'\to AB$, $\dim A'=d$, be the perfect quantum channel $\mathrm{id}_d$, the coherent channel $\Delta_d$ or the perfect classical channel $\overline{\mathrm{id}}_d$. There is a $0$-valid protocol $\mathbf P$ with
--   $$\mathbf P[\overline\Phi^{X_AX_B},(\mathcal N:\tau^{A'})]=\mathcal N\otimes\mathcal A_{\overline\Phi^{X_AX_B}},$$
--   where $\dim X_A=(\dim A')^2=d^2$, $\overline\Phi^{X_AX_B}=\overline\Phi_{d^2}$ is the maximally correlated state and $\tau^{A'}$ the maximally mixed state on $A'$; on the right $\mathcal N$ is the proper dynamic resource (any input).
--
--   Differences from the source:
--   - reading: P[Φ̄^{X_AX_B}, (N : τ^{A′})] = N ⊗ A_{Φ̄^{X_AX_B}} → Realizes: a 0-valid protocol on the depth-2 resource (A_{Φ̄_{d²}}, (N : τ_d)) whose output is exactly the resource N ⊗ A_{Φ̄_{d²}}, N taken as a proper dynamic resource (no test state); reason: the right-hand side carries no test state; the proof shows that N acts correctly on every input
--   - reading: η-validity ‖P̂_i(Ω) − ω_π(i)‖₁ ≤ η (Definition 1.7), with Ω the test state on A^rel B^rel only → the bound holds for every input state of A′B′ whose restriction to A^rel B^rel is Ω; reason: P_i also acts on the absolute inputs, so P̂_i(Ω) is determined only after fixing an extension of Ω; the book quantifies over extensions in (1.6) and Definition 1.12
--   - encoding: depth-ℓ resource = unordered collection; a protocol selects a permutation π (Definition 1.7); sequences (α_n)_{n≥1}; floors ⌊·⌋ → a list of finite resources; a protocol is built for the list order and Achieves allows any rearrangement L′ ~ L; sequences indexed from n = 0 (α_0 is data, referred to by (1.10) at n = 1 and by zα for zn < 1); Nat.floor and natural-number division; reason: choosing π is choosing the order of use, so the class of protocols is the same; same instances
--   - encoding: finite quantum systems A, B, … with density operators and quantum operations (QQ formalism, all spaces finite, p. 21) → finite types; states = PSD trace-one matrices; joint system AB = product type; operations = completely positive trace-preserving MatrixMap (Schrödinger picture); reason: every finite-dimensional Hilbert space with a basis is ℂ^X for a finite set X; same instances
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Lemma 1.11, p. 33

import Mathlib
import Definitions.hex_31.hex_01.Def_HarrowThesis_Resources_UnitRes

open scoped Matrix ComplexOrder MatrixMap Kronecker

namespace HarrowThesis.Resources

/-- **Lemma 1.11**, Harrow, *Applications of coherent classical communication and the Schur transform to quantum
information theory*, arXiv:quant-ph/0512255v1, p. 33. For an operation `N : A′ → AB` which is the
perfect quantum channel `id_d`, the coherent channel `Δ_d` or the perfect classical channel
`\overline{id}_d` (`d = dim A′`), there is a `0`-valid protocol `P` with
`P[Φ̄^{X_A X_B}, (N : τ^{A′})] = N ⊗ A_{Φ̄^{X_A X_B}}`, where `dim X_A = (dim A′)²` and `τ^{A′}` is the
maximally mixed state on `A′`. -/
theorem lemma_1_11 (d : ℕ) :
    Realizes [staticRes (maxCorr (d ^ 2)), chanTau (idChan d)]
        ((chanAbs (idChan d)).tensor (staticRes (maxCorr (d ^ 2)))) 0 ∧
      Realizes [staticRes (maxCorr (d ^ 2)), chanTau (cohChan d)]
        ((chanAbs (cohChan d)).tensor (staticRes (maxCorr (d ^ 2)))) 0 ∧
      Realizes [staticRes (maxCorr (d ^ 2)), chanTau (cidChan d)]
        ((chanAbs (cidChan d)).tensor (staticRes (maxCorr (d ^ 2)))) 0 := by sorry

end HarrowThesis.Resources
