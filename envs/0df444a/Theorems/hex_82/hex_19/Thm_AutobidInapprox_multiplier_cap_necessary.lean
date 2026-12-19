-- Prove2me | Theorems.hex_82.hex_19.Thm_AutobidInapprox_multiplier_cap_necessary
-- name    : AutobidInapprox.multiplier_cap_necessary
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:02:39.519554+00:00
-- url     : https://prove2.me/theorems/82192c7d-1d84-52e7-b880-c220ba8f34de
-- title:
--   The multiplier cap $M$ is necessary for existence of autobidding equilibria
-- statement:
--   This theorem formalizes the remark after Definition 2.1 that the multiplier cap $M$ is necessary for autobidding equilibria to exist.
--
--   Consider the instance with a single autobidder and a single item that the autobidder values at $v > 0$, with no reserve price and no signal, and multiplier cap $M$. Then:
--
--   1. for every $M \ge 1$ this instance has an autobidding equilibrium (Definition 2.1);
--   2. every autobidding equilibrium $(m, x)$ of this instance uses the maximal multiplier, $m = M$;
--   3. consequently, there is no pair $(m, x)$ that is an autobidding equilibrium of the instance with cap $M$ for **every** $M \ge m$.
--
--   The single autobidder faces no competition, so it pays $0$ while collecting value $v>0$, and its RoS constraint is never binding. Maximal pacing then forces its multiplier to the cap. If the cap were removed, the autobidder would want to raise its multiplier indefinitely and no equilibrium would exist. This is why Definition 2.1 restricts multipliers to $[1, M]$.
--
--   **Formalization Note** The instance is `Instance.mk (fun _ _ => v) M (fun _ => 0) (fun _ _ => 0) : Instance (Fin 1) (Fin 1)`; Item 3 expresses "no equilibrium without a cap" as the non-existence of a pair $(m,x)$ that is an equilibrium for all caps $M \ge m$.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Definition 2.1 and the remark following it (p. 8: an upper bound M on the multipliers is necessary to guarantee existence)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The multiplier cap `M` is necessary for existence** (arXiv:2602.09110v1, p. 8, after
Definition 2.1: "Imposing an upper bound `M` on the multipliers ... is necessary to guarantee
existence; otherwise, an autobidder without a binding RoS constraint would be inclined to increase
its multiplier indefinitely"). Take one autobidder and one item of value `v > 0`, with no reserve
price. For every cap `M ≥ 1` an autobidding equilibrium exists, but every equilibrium uses the
multiplier `m = M`. Consequently no pair `(m, x)` is an equilibrium for every cap `M ≥ m`: the
equilibrium multiplier grows without bound as the cap is removed. -/
theorem multiplier_cap_necessary (v : ℝ) (hv : 0 < v) :
    (∀ M : ℝ, 1 ≤ M → ∃ (m : Fin 1 → ℝ) (x : Fin 1 → Fin 1 → ℝ),
      (Instance.mk (fun _ _ => v) M (fun _ => 0) (fun _ _ => 0) :
        Instance (Fin 1) (Fin 1)).IsEquilibrium m x) ∧
    (∀ (M : ℝ) (m : Fin 1 → ℝ) (x : Fin 1 → Fin 1 → ℝ),
      (Instance.mk (fun _ _ => v) M (fun _ => 0) (fun _ _ => 0) :
        Instance (Fin 1) (Fin 1)).IsEquilibrium m x → m 0 = M) ∧
    ¬ ∃ (m : Fin 1 → ℝ) (x : Fin 1 → Fin 1 → ℝ), ∀ M : ℝ, m 0 ≤ M →
      (Instance.mk (fun _ _ => v) M (fun _ => 0) (fun _ _ => 0) :
        Instance (Fin 1) (Fin 1)).IsEquilibrium m x := by
  sorry

end AutobidInapprox
