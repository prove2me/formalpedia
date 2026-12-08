-- Prove2me | Theorems.hex_68.hex_b0.Thm_HarrowThesis_Tradeoffs_theorem_4_4
-- name    : HarrowThesis.Tradeoffs.theorem_4_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T15:35:10.261346+00:00
-- url     : https://prove2.me/theorems/68b07a63-c565-5961-8b96-308770ac31d3
-- title:
--   Theorem 4.4 (Grandmother) — ½I(A′;EE′|X_B)[q→q] + I(X_B;BE)[c→c] + ⟨ρ^{AB}⟩ ≥ ½I(A′;B|X_B)[q q] for every remote instrument
-- statement:
--   Let $\rho^{AB}$ be a state on finite systems $A,B$, let $|\psi\rangle\langle\psi|^{ABE}\supseteq\rho^{AB}$ be any purification (finite $E$), let $\mathbb T:A\to A'X_B$ be any remote instrument (completely positive maps $\mathcal T_x:A\to A'$ adding up to a CPTP map; the outcome register $X_B$ goes to Bob) and let $\widetilde{\mathbb T}:A\to A'E'X_B$ be any QP extension of $\mathbb T$, i.e. $\widetilde{\mathbb T}(\cdot)=\sum_x|x\rangle\langle x|^{X_B}\otimes V_x(\cdot)V_x^\dagger$ with $V_x:A\to A'E'$ and $\operatorname{Tr}_{E'}V_x(\cdot)V_x^\dagger=\mathcal T_x$. With $\sigma^{X_BA'BEE'}=\widetilde{\mathbb T}^{A\to A'E'X_B}(\psi^{ABE})$, the resource inequality (Definition 1.16)
--   $$\tfrac12I(A';EE'|X_B)_\sigma\,[q\to q]+I(X_B;BE)_\sigma\,[c\to c]+\langle\rho^{AB}\rangle\ \ge\ \tfrac12I(A';B|X_B)_\sigma\,[q\,q]\qquad(4.4)$$
--   holds.
--
--   Differences from the source:
--   - encoding: T̃ : A → A′E′X_B a QP extension of the instrument T (isometry A → A′E′E_X followed by dephasing E_X → X, pp. 23–24) → T̃(ρ) = Σ_x |x⟩⟨x| ⊗ V_x ρ V_x† with Tr_{E′}(V_x ρ V_x†) = T_x(ρ) for all x and ρ (IsQPExtension V T); reason: dephasing the isometry's E_X output in the basis {|x⟩} gives exactly this form with V_x = (⟨x|_{E_X} ⊗ 1)U, and conversely; same states σ
--   - encoding: subsystem groupings EE′, A′E′, BE in σ → moveEnv regroups X × ((A′ × E′) × (B × E)) as X × (A′ × (B × (E′ × E))); I(X;BE) is read before regrouping; reason: von Neumann entropies are invariant under reordering tensor factors; same values
--   - encoding: a rate z ≥ 0 in z[q → q], z[c → c], z[q q] (Definition 1.20 defines zα for z > 0; the regions contain rate 0) → rate z α = z • α if 0 < z, and the null resource otherwise; reason: a rate-0 term means the resource is absent; every rate used is ≥ 0 (region coordinates by definition, entropic coefficients by strong subadditivity), so no instance changes
--   - encoding: finite quantum systems A, B, … with density operators and quantum operations (QQ formalism, all spaces finite, p. 21) → finite types; states = PSD trace-one matrices; joint system AB = product type; operations = completely positive trace-preserving MatrixMap (Schrödinger picture); reason: every finite-dimensional Hilbert space with a basis is ℂ^X for a finite set X; same instances
--   - encoding: depth-ℓ resource = unordered collection; a protocol selects a permutation π (Definition 1.7); sequences (α_n)_{n≥1}; floors ⌊·⌋ → a list of finite resources; a protocol is built for the list order and Achieves allows any rearrangement L′ ~ L; sequences indexed from n = 0 (α_0 is data, referred to by (1.10) at n = 1 and by zα for zn < 1); Nat.floor and natural-number division; reason: choosing π is choosing the order of use, so the class of protocols is the same; same instances
--   - reading: "there exists an integer k" in Definition 1.16 → k ≥ 1; reason: ⌊n/k⌋ and "k sequential uses" are meaningless for k ≤ 0
--   - reading: (1.6) "for every ζ1 ⊃ ω1, ζ2 := (E_A ⊗ E_B)ζ1 ⊃ ω2" → every state on A′₂B′₂ extending ω2 is mapped by E_A ⊗ E_B to an extension of ω1; reason: E_A ⊗ E_B : A′₂B′₂ → A′₁B′₁ can only act on states of A′₂B′₂; the printed direction does not type-check, and "valid simulation" means valid inputs of N2 are encoded into valid inputs of N1
--   - reading: η-validity ‖P̂_i(Ω) − ω_π(i)‖₁ ≤ η (Definition 1.7), with Ω the test state on A^rel B^rel only → the bound holds for every input state of A′B′ whose restriction to A^rel B^rel is Ω; reason: P_i also acts on the absolute inputs, so P̂_i(Ω) is determined only after fixing an extension of Ω; the book quantifies over extensions in (1.6) and Definition 1.12
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Theorem 4.4, p. 104

import Mathlib
import Definitions.hex_37.hex_0c.Def_HarrowThesis_Tradeoffs_Regions

open scoped Matrix ComplexOrder MatrixMap Pointwise

namespace HarrowThesis.Tradeoffs

/-- **Theorem 4.4 (Grandmother)**, Harrow, arXiv:quant-ph/0512255v1, p. 104. Given a static
resource `ρ^{AB}`, for any remote instrument `T : A → A′X_B` (CP maps `T_x : A → A′` adding up
to a CPTP map; the outcome `x` goes to Bob), any purification `|ψ⟩⟨ψ|^{ABE} ⊇ ρ^{AB}` and any QP
extension `T̃ : A → A′E′X_B` of `T` (`Tr_{E′}(V_x · V_x†) = T_x`), with
`σ^{X_B A′ B E E′} = T̃(ψ^{ABE})`, the resource inequality (4.4) holds:
`½ I(A′; EE′|X_B)_σ [q → q] + I(X_B; BE)_σ [c → c] + ⟨ρ^{AB}⟩ ≥ ½ I(A′; B|X_B)_σ [q q]`. -/
theorem theorem_4_4 {A B E X A' E' : Type} [Fintype A] [Fintype B] [Fintype E] [Fintype X]
    [Fintype A'] [Fintype E'] [DecidableEq A] [DecidableEq B] [DecidableEq E] [DecidableEq X]
    [DecidableEq A'] [DecidableEq E']
    (ρ : Matrix (A × B) (A × B) ℂ)
    (ψ : A × (B × E) → ℂ) (hψ : IsPurification ψ ρ)
    (T : X → MatrixMap A A' ℂ) (hT : IsInstrument T)
    (V : X → Matrix (A' × E') A ℂ) (hV : IsQPExtension V T) :
    (rate ((1 / 2 : ℝ) * condMutInfoPE (moveEnv (instrState (fun x => MatrixMap.conj (V x)) (pureProj ψ)))) qubit + rate (mutInfoXBE (instrState (fun x => MatrixMap.conj (V x)) (pureProj ψ))) cbit + staticIID ρ).Ge (rate ((1 / 2 : ℝ) * condMutInfoPB (moveEnv (instrState (fun x => MatrixMap.conj (V x)) (pureProj ψ)))) ebit) := by sorry

end HarrowThesis.Tradeoffs
