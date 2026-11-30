-- Prove2me | Theorems.hex_5a.hex_3b.Thm_WeightedSpectralSketch_LowerBound_routing_core
-- name    : WeightedSpectralSketch.LowerBound.routing_core
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:08:27.140619+00:00
-- url     : https://prove2.me/theorems/5a3bdfc1-9724-54f3-a469-de25363f8ade
-- title:
--   Combinatorial core of low-cost routing on the block cycle
-- statement:
--   Let $\ell\ge10$ be even and let $G$ be an arrow relation on $\ell$ objects (the reserve–auxiliary pairs). Place the objects on the $\ell$ positions of the block cycle by a uniformly random permutation $\rho$, so that positions $a,c$ carry an arrow $a\to c$ iff $G(\rho(a),\rho(c))$. A position $i$ is *usable* if at most $(\ell-1)/100$ other positions $j$ lack the arrow $i\to j$ and at most $(\ell-1)/100$ lack $j\to i$. Let $E$ be the event that fewer than $\ell/100$ positions are unusable and positions $0$ and $\ell/2$ are usable.
--
--   There is a rule that chooses, from the arrow relation on positions alone, a path $0=i_0<i_1<\dots<i_m=\ell/2$ whose consecutive positions carry arrows whenever $E$ holds, such that for every $G$
--   $$\mathbb E_\rho\Big[\sum_{a=1}^mL(i_a,i_{a-1})^8\,;\,E\Big]\le25\,\ell\,\Pr_\rho\{E\}.$$
--
--   The source chooses a path through usable blocks visiting the maximum number of blocks; a long step forces every block in between to fail an insertion condition, which is unlikely under a random order. This is the deterministic-plus-permutation core of Lemma 5.5.
--
--   **Formalization Note** The arrow relation on positions is `fun a c => G (ρ a) (ρ c)`; the cost is the published `pathCost`; the expectation and probability are written as sums and counts over `Equiv.Perm (Fin ℓ)`.
-- source:
--   Y. Chen, Y. Chen, M. Yang, A Tight Superlinear Lower Bound on the Sketching Dimension of Weighted Spectral Sparsification, STOC 2027 submission #109, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/109.pdf, pp. 17–20, proof of Lemma 5.5

import Mathlib
import Definitions.hex_ff.hex_ea.Def_WeightedSpectralSketch_LowerBound_Ring
import Definitions.hex_63.hex_6a.Def_WeightedSpectralSketch_LowerBound_Reserve

namespace WeightedSpectralSketch.LowerBound

open Classical in
/-- The combinatorial core of Lemma 5.5, pp. 17–20 (routing with bounded expected cost), for a
fixed arrow relation `G` on the `ℓ` reserve–auxiliary pairs whose order on the ring is uniformly
random. A block `i` of an arrow relation `H` on positions is *usable* if at most `(ℓ-1)/100` other
blocks `j` lack the arrow `i → j` and at most `(ℓ-1)/100` lack `j → i`; the event `E` is that fewer
than `ℓ/100` blocks are unusable and blocks `0` and `ℓ/2` are usable. There is a rule `path`
choosing, from the arrow relation alone, an increasing arrow path `0 = i₀ < ⋯ < i_m = ℓ/2` on `E`,
such that for every `G`, placing the pairs on the ring by a uniform permutation `ρ` (positions `a`,
`c` carry the pairs `ρ a`, `ρ c`) gives `E[∑ L(i_j, i_{j-1})⁸ ; E] ≤ 25 ℓ · Pr{E}`. -/
theorem routing_core {ℓ : ℕ} [NeZero ℓ] (hℓ : 10 ≤ ℓ) (hℓe : Even ℓ) :
    ∃ path : (Fin ℓ → Fin ℓ → Prop) → List (Fin ℓ), ∀ G : Fin ℓ → Fin ℓ → Prop,
      let U : (Fin ℓ → Fin ℓ → Prop) → Fin ℓ → Prop := fun H i =>
        100 * (Finset.univ.filter fun j => j ≠ i ∧ ¬ H i j).card ≤ ℓ - 1 ∧
          100 * (Finset.univ.filter fun j => j ≠ i ∧ ¬ H j i).card ≤ ℓ - 1
      let Ev : (Fin ℓ → Fin ℓ → Prop) → Prop := fun H =>
        100 * (Finset.univ.filter fun i => ¬ U H i).card < ℓ ∧ U H 0 ∧ U H (halfBlock ℓ)
      (Ev G → (path G).head? = some 0 ∧ (path G).getLast? = some (halfBlock ℓ) ∧
          (path G).IsChain (fun a c => a < c ∧ G a c)) ∧
      (∑ ρ : Equiv.Perm (Fin ℓ),
          if Ev (fun a c => G (ρ a) (ρ c)) then
            (pathCost ℓ (path fun a c => G (ρ a) (ρ c)) : ℝ) else 0) ≤
        25 * (ℓ : ℝ) *
          ((Finset.univ.filter fun ρ : Equiv.Perm (Fin ℓ) =>
            Ev (fun a c => G (ρ a) (ρ c))).card : ℝ) := by sorry

end WeightedSpectralSketch.LowerBound
