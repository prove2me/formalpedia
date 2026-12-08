-- Prove2me | Theorems.hex_4b.hex_f3.Thm_HarrowThesis_Tradeoffs_theorem_4_6
-- name    : HarrowThesis.Tradeoffs.theorem_4_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T15:35:08.163492+00:00
-- url     : https://prove2.me/theorems/4bf323aa-a01e-50f0-b87e-3890d1ecae28
-- title:
--   Theorem 4.6 — the noisy super-dense coding region C_NSD(ρ) is the regularized closure of R ≤ Q + max{I(A′⟩BX) : H(A′|X) ≤ Q}
-- statement:
--   Let $\rho^{AB}$ be a state on finite systems $A,B$. The noisy super-dense coding capacity region $C_{\rm NSD}(\rho^{AB})$ — the pairs $(Q,R)$ with $Q\ge0$, $R\ge0$ and $\langle\rho^{AB}\rangle+Q\,[q\to q]\ge R\,[c\to c]$ (4.5) — equals
--   $$\widetilde C_{\rm NSD}(\rho^{AB}):=\overline{\bigcup_{l=1}^\infty\tfrac1l\,\widetilde C^{(1)}_{\rm NSD}((\rho^{AB})^{\otimes l})},$$
--   where $\widetilde C^{(1)}_{\rm NSD}(\rho^{AB})$ is the set of all $R\ge0$, $Q\ge0$ with $R\le Q+\max_\sigma\{I(A'\rangle BX)_\sigma:H(A'|X)_\sigma\le Q\}$, and $\sigma^{XA'B}=\sum_xp_x|x\rangle\langle x|^X\otimes\mathcal E_x^{A\to A'}(\rho^{AB})$ (4.6) for an ensemble of operations $(p_x,\mathcal E_x)$, $\mathcal E_x:A\to A'$ (the maximum taken over every such ensemble, of every finite size and output dimension).
--
--   Differences from the source:
--   - reading: max_σ over ensembles with finite but unbounded label sets and dimensions → a supremum in EReal over label sets Fin m and systems A′ = Fin k, E′ = Fin k′, E = Fin e of every size; reason: attainment of the maximum is not proved in the thesis (pitfall of the brief); EReal has no junk value, and the families are nonempty (trivial ensemble), so the supremum is a real number ≥ 0 whenever the bound Q or R is ≥ 0
--   - encoding: systems X, A′, E′, E of arbitrary finite dimension in the one-shot formulas → Fin m, Fin k, Fin k′, Fin e; reason: every finite system is isomorphic to some Fin d, and the entropic quantities are invariant under relabelling of bases; same values
--   - encoding: (ρ^{AB})^{⊗l} on A^n B^n (Alice holds A^l, Bob B^l) → bipPow ρ l on (Fin l → A) × (Fin l → B); reason: the same state with the tensor factors regrouped into Alice's and Bob's halves; same instances
--   - encoding: closure(⋃_{l=1}^∞ (1/l) C̃^{(1)}((ρ^{AB})^{⊗l})) and (Q, R) pairs → closure (⋃ l ≥ 1, (l : ℝ)⁻¹ • C l) in ℝ × ℝ with the product topology; the first coordinate is the first-named rate of the region; reason: the plane ℝ² with its usual topology; pointwise scaling of sets is the book's (1/l)C
--   - encoding: σ^{XA′B} of (4.6), which has no environment → nsdState on the layout X × (A′ × (B × Unit)) (envUnit ρ, trivial E); reason: summing over a one-element environment changes no marginal; same values
--   - encoding: a rate z ≥ 0 in z[q → q], z[c → c], z[q q] (Definition 1.20 defines zα for z > 0; the regions contain rate 0) → rate z α = z • α if 0 < z, and the null resource otherwise; reason: a rate-0 term means the resource is absent; every rate used is ≥ 0 (region coordinates by definition, entropic coefficients by strong subadditivity), so no instance changes
--   - encoding: finite quantum systems A, B, … with density operators and quantum operations (QQ formalism, all spaces finite, p. 21) → finite types; states = PSD trace-one matrices; joint system AB = product type; operations = completely positive trace-preserving MatrixMap (Schrödinger picture); reason: every finite-dimensional Hilbert space with a basis is ℂ^X for a finite set X; same instances
--   - encoding: depth-ℓ resource = unordered collection; a protocol selects a permutation π (Definition 1.7); sequences (α_n)_{n≥1}; floors ⌊·⌋ → a list of finite resources; a protocol is built for the list order and Achieves allows any rearrangement L′ ~ L; sequences indexed from n = 0 (α_0 is data, referred to by (1.10) at n = 1 and by zα for zn < 1); Nat.floor and natural-number division; reason: choosing π is choosing the order of use, so the class of protocols is the same; same instances
--   - reading: "there exists an integer k" in Definition 1.16 → k ≥ 1; reason: ⌊n/k⌋ and "k sequential uses" are meaningless for k ≤ 0
--   - reading: (1.6) "for every ζ1 ⊃ ω1, ζ2 := (E_A ⊗ E_B)ζ1 ⊃ ω2" → every state on A′₂B′₂ extending ω2 is mapped by E_A ⊗ E_B to an extension of ω1; reason: E_A ⊗ E_B : A′₂B′₂ → A′₁B′₁ can only act on states of A′₂B′₂; the printed direction does not type-check, and "valid simulation" means valid inputs of N2 are encoded into valid inputs of N1
--   - reading: η-validity ‖P̂_i(Ω) − ω_π(i)‖₁ ≤ η (Definition 1.7), with Ω the test state on A^rel B^rel only → the bound holds for every input state of A′B′ whose restriction to A^rel B^rel is Ω; reason: P_i also acts on the absolute inputs, so P̂_i(Ω) is determined only after fixing an extension of Ω; the book quantifies over extensions in (1.6) and Definition 1.12
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Theorem 4.6, p. 105

import Mathlib
import Definitions.hex_37.hex_0c.Def_HarrowThesis_Tradeoffs_Regions

open scoped Matrix ComplexOrder MatrixMap Pointwise

namespace HarrowThesis.Tradeoffs

/-- **Theorem 4.6.** Harrow, arXiv:quant-ph/0512255v1, p. 105. The noisy super-dense coding capacity region `C_NSD(ρ^{AB})` (pairs `(Q, R)`, `Q, R ≥ 0`, with `⟨ρ^{AB}⟩ + Q [q → q] ≥ R [c → c]`, (4.5)) equals `C̃_NSD(ρ^{AB}) := closure(⋃_{l ≥ 1} (1/l) C̃^{(1)}_NSD((ρ^{AB})^{⊗l}))`, where `C̃^{(1)}_NSD(ρ^{AB})` is the set of `R ≥ 0`, `Q ≥ 0` with `R ≤ Q + max_σ {I(A′⟩BX)_σ : H(A′|X)_σ ≤ Q}`, `σ^{XA′B} = Σ_x p_x |x⟩⟨x|^X ⊗ E_x^{A→A′}(ρ^{AB})` (4.6) for an ensemble of operations `(p_x, E_x)`. The `max` is a supremum over ensembles of every finite size and dimension. -/
theorem theorem_4_6 {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : HarrowThesis.Resources.IsDensity ρ) :
    capNSD ρ = nsdRegion ρ := by sorry

end HarrowThesis.Tradeoffs
