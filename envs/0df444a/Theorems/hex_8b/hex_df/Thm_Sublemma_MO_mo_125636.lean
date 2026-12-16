-- Prove2me | Theorems.hex_8b.hex_df.Thm_Sublemma_MO_mo_125636
-- name    : Sublemma.MO.mo_125636
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T19:15:38.779875+00:00
-- url     : https://prove2.me/theorems/8bdf59ce-6697-53b0-9a3c-d06c2a962510
-- title:
--   The empty supremum obstruction for pointed cones
-- statement:
--   Let $C$ be a closed pointed cone containing zero in an infinite-dimensional real Banach space, closed under addition and nonnegative scaling. Order the space by $x\le_C y$ when $y-x\in C$. If $C$ has nonempty interior and every finite subset, including the empty set, has a supremum, it cannot be regular. Regularity means that every increasing sequence with an upper bound converges in norm.
-- source:
--   https://mathoverflow.net/questions/125636

import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_125636 : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V],
      let ConeLE (C : Set V) (x y : V) : Prop := y - x ∈ C
      let IsCone (C : Set V) : Prop :=
        IsClosed C ∧ 0 ∈ C ∧ (∀ a : ℝ, 0 ≤ a → ∀ x ∈ C, a • x ∈ C) ∧
          (∀ x ∈ C, -x ∈ C → x = 0) ∧ ∀ x ∈ C, ∀ y ∈ C, x + y ∈ C
      let Solid (C : Set V) : Prop := (interior C).Nonempty
      let IsSupCone (C : Set V) (s : Set V) (u : V) : Prop :=
        (∀ x ∈ s, ConeLE C x u) ∧ ∀ w : V, (∀ x ∈ s, ConeLE C x w) → ConeLE C u w
      let Minihedral (C : Set V) : Prop :=
        ∀ s : Finset V, ∃ u, IsSupCone C (↑s : Set V) u
      let Regular (C : Set V) : Prop :=
        ∀ (x : ℕ → V) (u : V),
          (∀ n, ConeLE C (x n) (x (n + 1))) → (∀ n, ConeLE C (x n) u) →
            ∃ L : V, Filter.Tendsto x Filter.atTop (nhds L)
      ¬FiniteDimensional ℝ V →
      ∀ C : Set V, IsCone C → Solid C → Minihedral C → ¬Regular C := by sorry
end Sublemma.MO
