-- Prove2me | Theorems.hex_d9.hex_02.Thm_RamanujanLiftTower136_Tower_rotation_map_conventions
-- name    : RamanujanLiftTower136.Tower.rotation_map_conventions
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:29:40.761264+00:00
-- url     : https://prove2.me/theorems/d902c14d-b36b-5dcd-910a-47a19e3b20c9
-- title:
--   Rotation maps: $\mathrm{Rot}^2=\mathrm{id}$, symmetric adjacency, lifted rotation is an involution
-- statement:
--   This formalizes the rotation-map conventions of Section 2 for graphs specified by permutations.
--
--   **Setting.** Let $V$ be a finite vertex set. Let $f_1,\dots,f_d$ be permutations of $V$, and let $j\mapsto j^*$ be an involution of the label set with $f_{j^*}=f_j^{-1}$.
--
--   1. **Rotation map.** The map $\operatorname{Rot}(t,j)=(f_j(t),j^*)$ satisfies $\operatorname{Rot}^2=\mathrm{id}$.
--
--   2. **Symmetry of adjacency.** The adjacency operator $(Ah)(t)=\sum_{j}h(f_j(t))$ is symmetric. For all $g,h:V\to\mathbb C$,
--   $$\sum_{t}g(t)\,(Ah)(t)=\sum_t h(t)\,(Ag)(t).$$
--
--   3. **Lifted rotation rule.** Let $\beta:V\times[d]\to\{0,1\}$ be lift bits satisfying the reversal condition $\beta(t,j)=\beta(f_j(t),j^*)$. Then the lifted rule
--   $$((t,b),j)\longmapsto\big((f_j(t),\,b\oplus\beta(t,j)),\,j^*\big)$$
--   is again an involution, so it defines a two-sheeted label-preserving cover. By construction its first coordinate is the base neighbor $f_j(t)$.
--
--   **Formalization Note** Lift bits are Booleans, and $\oplus$ is `xor`. The pairing in part 2 is the bilinear counting form, matching the counting inner product of Section 4 for real-valued functions.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 2 (Notation): 'An involution j ↦ j* satisfies f_{j*} = f_j^{-1} ... Rot_G(t,j) := (f_j(t), j*), Rot_G^2 = id', the adjacency operator, and 'A lift bit β(t,j) specifies the lifted rotation rule ((t,b),j) ↦ ((f_j(t), b ⊕ β(t,j)), j*) ... reversal requires β(t,j) = β(f_j(t), j*)'; also (4.3)-(4.4) 'Thus equation (4.3) is symmetric'

import Mathlib

theorem RamanujanLiftTower136.Tower.rotation_map_conventions :
    ∀ {V : Type} [Fintype V] {d : ℕ} (f : Fin d → Equiv.Perm V) (r : Fin d → Fin d),
      Function.Involutive r → (∀ j, f (r j) = (f j)⁻¹) →
      (∀ (t : V) (j : Fin d),
        (fun x : V × Fin d => (f x.2 x.1, r x.2)) ((fun x : V × Fin d => (f x.2 x.1, r x.2)) (t, j)) =
          (t, j)) ∧
      (∀ g h : V → ℂ, ∑ t, g t * ∑ j, h (f j t) = ∑ t, h t * ∑ j, g (f j t)) ∧
      (∀ β : V → Fin d → Bool, (∀ t j, β t j = β (f j t) (r j)) →
        ∀ (t : V) (b : Bool) (j : Fin d),
          (fun x : (V × Bool) × Fin d => ((f x.2 x.1.1, xor x.1.2 (β x.1.1 x.2)), r x.2))
            ((fun x : (V × Bool) × Fin d => ((f x.2 x.1.1, xor x.1.2 (β x.1.1 x.2)), r x.2))
              ((t, b), j)) = ((t, b), j)) := by sorry
