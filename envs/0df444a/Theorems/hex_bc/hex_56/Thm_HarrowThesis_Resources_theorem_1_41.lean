-- Prove2me | Theorems.hex_bc.hex_56.Thm_HarrowThesis_Resources_theorem_1_41
-- name    : HarrowThesis.Resources.theorem_1_41
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:24:40.829109+00:00
-- url     : https://prove2.me/theorems/bc562725-5761-5c26-823f-30d99267d418
-- title:
--   Theorem 1.41 — a static i.i.d. ensemble with flags on both sides dominates the convex combination Σ_x p_x ⟨ρ_x⟩
-- statement:
--   Let $p$ be a probability distribution on a finite set $X$ and $\rho_x^{AB}$ states, and let $\alpha=\langle\sigma\rangle$ be the static i.i.d. resource of
--   $$\sigma^{AX_ABX_B}=\sum_xp_x|x\rangle\langle x|^{X_A}\otimes|x\rangle\langle x|^{X_B}\otimes\rho_x^{AB}$$
--   (Alice and Bob share an ensemble of bipartite states and both know which state they hold), and $\alpha_x=\langle\rho_x\rangle$. Then $\alpha\ge\sum_xp_x\alpha_x$, the sum running over the $x$ with $p_x>0$.
--
--   Differences from the source:
--   - reading: α ≥ Σ_x p_x α_x → α ≥ Σ over the x with p_x > 0 of p_x α_x, the sum being iterated + (Definition 1.19) in the order of a list of those x; reason: scaling is defined only for z > 0 (Definition 1.20); letters with p_x = 0 contribute nothing; the order of a sum does not matter because a protocol may use the entries in any order
--   - encoding: finite quantum systems A, B, … with density operators and quantum operations (QQ formalism, all spaces finite, p. 21) → finite types; states = PSD trace-one matrices; joint system AB = product type; operations = completely positive trace-preserving MatrixMap (Schrödinger picture); reason: every finite-dimensional Hilbert space with a basis is ℂ^X for a finite set X; same instances
--   - encoding: depth-ℓ resource = unordered collection; a protocol selects a permutation π (Definition 1.7); sequences (α_n)_{n≥1}; floors ⌊·⌋ → a list of finite resources; a protocol is built for the list order and Achieves allows any rearrangement L′ ~ L; sequences indexed from n = 0 (α_0 is data, referred to by (1.10) at n = 1 and by zα for zn < 1); Nat.floor and natural-number division; reason: choosing π is choosing the order of use, so the class of protocols is the same; same instances
--   - reading: "any integer k" in (1.11) and "there exists an integer k" in Definition 1.16 → k ≥ 1; reason: ⌊n/k⌋ and "k sequential uses" are meaningless for k ≤ 0; k = 0 in (1.11) would empty R
--   - reading: (1.6) "for every ζ1 ⊃ ω1, ζ2 := (E_A ⊗ E_B)ζ1 ⊃ ω2" → every state on A′₂B′₂ extending ω2 is mapped by E_A ⊗ E_B to an extension of ω1; reason: E_A ⊗ E_B : A′₂B′₂ → A′₁B′₁ can only act on states of A′₂B′₂; the printed direction does not type-check, and "valid simulation" means valid inputs of N2 are encoded into valid inputs of N1
--   - reading: η-validity ‖P̂_i(Ω) − ω_π(i)‖₁ ≤ η (Definition 1.7), with Ω the test state on A^rel B^rel only → the bound holds for every input state of A′B′ whose restriction to A^rel B^rel is Ω; reason: P_i also acts on the absolute inputs, so P̂_i(Ω) is determined only after fixing an extension of Ω; the book quantifies over extensions in (1.6) and Definition 1.12
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Theorem 1.41, p. 43

import Mathlib
import Definitions.hex_31.hex_01.Def_HarrowThesis_Resources_UnitRes

open scoped Matrix ComplexOrder MatrixMap Kronecker

namespace HarrowThesis.Resources

/-- **Theorem 1.41**, Harrow, *Applications of coherent classical communication and the Schur transform to quantum
information theory*, arXiv:quant-ph/0512255v1, p. 43. Let `σ^{AX_ABX_B} = Σ_x p_x |x⟩⟨x|^{X_A} ⊗
|x⟩⟨x|^{X_B} ⊗ ρ_x^{AB}` (a probability distribution `p` on a finite set `X`, states `ρ_x`), let
`α = ⟨σ⟩` (static i.i.d.) and `α_x = ⟨ρ_x⟩`. Then `α ≥ Σ_x p_x α_x`, the sum running over the `x` with
`p_x > 0` (scaling is defined for positive reals). -/
theorem theorem_1_41 {X A B : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (p : X → ℝ) (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (ρ : X → Matrix (A × B) (A × B) ℂ) (hρ : ∀ x, IsDensity (ρ x)) :
    (AsymRes.iid (staticRes (flaggedState p ρ))).Ge
      (AsymRes.sum ((Finset.univ.filter (fun x => 0 < p x)).toList.map
        (fun x => p x • AsymRes.iid (staticRes (ρ x))))) := by sorry

end HarrowThesis.Resources
