-- Prove2me | Theorems.hex_9b.hex_cd.Thm_HarrowThesis_Tradeoffs_corollary_4_5
-- name    : HarrowThesis.Tradeoffs.corollary_4_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T15:35:09.080168+00:00
-- url     : https://prove2.me/theorems/9bcda19f-fb3c-587d-b1a3-9e5fac19fb45
-- title:
--   Corollary 4.5 — for an ensemble of operations the cbit cost I(X_B;BE) of the grandmother vanishes
-- statement:
--   In the setting of Theorem 4.4, let the remote instrument correspond to an ensemble of operations $(p_x,\mathcal E_x)$, $\mathcal E_x:A\to A'$ CPTP, via $\mathbb T:\rho^A\mapsto\sum_xp_x|x\rangle\langle x|^{X_B}\otimes\mathcal E_x(\rho^A)$ (so $\mathcal T_x=p_x\mathcal E_x$). Let $|\psi\rangle\langle\psi|^{ABE}\supseteq\rho^{AB}$ be any purification of a state $\rho^{AB}$, $\widetilde{\mathbb T}$ any QP extension of $\mathbb T$ ($V_x:A\to A'E'$ with $\operatorname{Tr}_{E'}V_x(\cdot)V_x^\dagger=p_x\mathcal E_x$) and $\sigma=\widetilde{\mathbb T}(\psi^{ABE})$. Then the $[c\to c]$ term of (4.4) vanishes identically: $I(X_B;BE)_\sigma=0$, and
--   $$\tfrac12I(A';EE'|X_B)_\sigma\,[q\to q]+\langle\rho^{AB}\rangle\ \ge\ \tfrac12I(A';B|X_B)_\sigma\,[q\,q].$$
--
--   Differences from the source:
--   - reading: "Then the [c → c] term from Eq. (4.4) vanishes identically" → I(X_B; BE)_σ = 0, and (4.4) holds with the [c → c] term removed; reason: the coefficient of [c → c] in (4.4) is I(X_B; BE)_σ; "vanishes" says it is 0, and the corollary is used in the proofs of Theorems 4.6 and 4.7 as the RI without the cbit term
--   - encoding: T̃ : A → A′E′X_B a QP extension of the instrument T (isometry A → A′E′E_X followed by dephasing E_X → X, pp. 23–24) → T̃(ρ) = Σ_x |x⟩⟨x| ⊗ V_x ρ V_x† with Tr_{E′}(V_x ρ V_x†) = T_x(ρ) for all x and ρ (IsQPExtension V T); reason: dephasing the isometry's E_X output in the basis {|x⟩} gives exactly this form with V_x = (⟨x|_{E_X} ⊗ 1)U, and conversely; same states σ
--   - encoding: subsystem groupings EE′, A′E′, BE in σ → moveEnv regroups X × ((A′ × E′) × (B × E)) as X × (A′ × (B × (E′ × E))); I(X;BE) is read before regrouping; reason: von Neumann entropies are invariant under reordering tensor factors; same values
--   - encoding: a rate z ≥ 0 in z[q → q], z[c → c], z[q q] (Definition 1.20 defines zα for z > 0; the regions contain rate 0) → rate z α = z • α if 0 < z, and the null resource otherwise; reason: a rate-0 term means the resource is absent; every rate used is ≥ 0 (region coordinates by definition, entropic coefficients by strong subadditivity), so no instance changes
--   - encoding: finite quantum systems A, B, … with density operators and quantum operations (QQ formalism, all spaces finite, p. 21) → finite types; states = PSD trace-one matrices; joint system AB = product type; operations = completely positive trace-preserving MatrixMap (Schrödinger picture); reason: every finite-dimensional Hilbert space with a basis is ℂ^X for a finite set X; same instances
--   - encoding: depth-ℓ resource = unordered collection; a protocol selects a permutation π (Definition 1.7); sequences (α_n)_{n≥1}; floors ⌊·⌋ → a list of finite resources; a protocol is built for the list order and Achieves allows any rearrangement L′ ~ L; sequences indexed from n = 0 (α_0 is data, referred to by (1.10) at n = 1 and by zα for zn < 1); Nat.floor and natural-number division; reason: choosing π is choosing the order of use, so the class of protocols is the same; same instances
--   - reading: "there exists an integer k" in Definition 1.16 → k ≥ 1; reason: ⌊n/k⌋ and "k sequential uses" are meaningless for k ≤ 0
--   - reading: (1.6) "for every ζ1 ⊃ ω1, ζ2 := (E_A ⊗ E_B)ζ1 ⊃ ω2" → every state on A′₂B′₂ extending ω2 is mapped by E_A ⊗ E_B to an extension of ω1; reason: E_A ⊗ E_B : A′₂B′₂ → A′₁B′₁ can only act on states of A′₂B′₂; the printed direction does not type-check, and "valid simulation" means valid inputs of N2 are encoded into valid inputs of N1
--   - reading: η-validity ‖P̂_i(Ω) − ω_π(i)‖₁ ≤ η (Definition 1.7), with Ω the test state on A^rel B^rel only → the bound holds for every input state of A′B′ whose restriction to A^rel B^rel is Ω; reason: P_i also acts on the absolute inputs, so P̂_i(Ω) is determined only after fixing an extension of Ω; the book quantifies over extensions in (1.6) and Definition 1.12
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Corollary 4.5, p. 105

import Mathlib
import Definitions.hex_37.hex_0c.Def_HarrowThesis_Tradeoffs_Regions

open scoped Matrix ComplexOrder MatrixMap Pointwise

namespace HarrowThesis.Tradeoffs

/-- **Corollary 4.5**, Harrow, arXiv:quant-ph/0512255v1, p. 105. In Theorem 4.4, let the remote
instrument `T : A → A′X_B` correspond to an ensemble of operations `(p_x, E_x)`,
`E_x : A → A′` CPTP, via `T : ρ^A ↦ Σ_x p_x |x⟩⟨x|^{X_B} ⊗ E_x(ρ^A)` (i.e. `T_x = p_x E_x`).
Then the `[c → c]` term of (4.4) vanishes identically: `I(X_B; BE)_σ = 0` for
`σ = T̃(ψ^{ABE})`, and (4.4) reads
`½ I(A′; EE′|X_B)_σ [q → q] + ⟨ρ^{AB}⟩ ≥ ½ I(A′; B|X_B)_σ [q q]`. -/
theorem corollary_4_5 {A B E X A' E' : Type} [Fintype A] [Fintype B] [Fintype E] [Fintype X]
    [Fintype A'] [Fintype E'] [DecidableEq A] [DecidableEq B] [DecidableEq E] [DecidableEq X]
    [DecidableEq A'] [DecidableEq E']
    (ρ : Matrix (A × B) (A × B) ℂ)
    (ψ : A × (B × E) → ℂ) (hψ : IsPurification ψ ρ)
    (p : X → ℝ) (Eops : X → MatrixMap A A' ℂ) (hE : IsEnsembleOps p Eops)
    (V : X → Matrix (A' × E') A ℂ) (hV : IsQPExtension V (fun x => (p x : ℂ) • Eops x)) :
    mutInfoXBE (instrState (fun x => MatrixMap.conj (V x)) (pureProj ψ)) = 0 ∧ (rate ((1 / 2 : ℝ) * condMutInfoPE (moveEnv (instrState (fun x => MatrixMap.conj (V x)) (pureProj ψ)))) qubit + staticIID ρ).Ge (rate ((1 / 2 : ℝ) * condMutInfoPB (moveEnv (instrState (fun x => MatrixMap.conj (V x)) (pureProj ψ)))) ebit) := by sorry

end HarrowThesis.Tradeoffs
