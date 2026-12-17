-- Prove2me | Theorems.hex_5a.hex_24.Thm_FTOneShotEnt_lemma_2_4_2
-- name    : FTOneShotEnt.lemma_2_4_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:23:34.455577+00:00
-- url     : https://prove2.me/theorems/5a24477f-817d-503a-9d28-79c3d9dfe33d
-- title:
--   Lemma 2.4.2 — properties of local stochastic Pauli noise
-- statement:
--   Let $C$ be a depth-$D$ circuit on $n$ qubits with wires $W_C=[D]\times[n]$, and let all random Paulis below live on a common probability space.
--
--   1. If $F\sim\mathcal N^{\mathsf P}_C(p)$ and $F'$ is stochastic Pauli noise on $C$ with $\operatorname{supp}F'\subseteq\operatorname{supp}F$ with certainty, then $F'\sim\mathcal N^{\mathsf P}_C(p)$.
--   2. If $F\sim\mathcal N^{\mathsf P}_C(p)$ and $\pi:W_C\to W_C$ is a permutation, then $F\circ\pi\sim\mathcal N^{\mathsf P}_C(p)$.
--   3. If $F_i\sim\mathcal N^{\mathsf P}_C(p_i)$, $1\le i\le r$, are possibly dependent, then
--   $$F_1\cdots F_r\sim\mathcal N^{\mathsf P}_C(p'),\qquad p'=r\max_i p_i^{1/r}.$$
--
--   These closure properties are the bookkeeping behind every noise transformation of the paper.
--
--   **Formalization Note** The product $F_1\cdots F_r$ is taken wire by wire, modulo phase.
--
--   Differences from the source:
--   - encoding: random Pauli fault with Pr[W ⊆ supp F] ≤ p^|W|, p ∈ [0,1] → measurable fault-valued map on a probability space, inequality for every real p, 0 ≤ p ≤ 1 where the strength is quantified; reason: same random variables; for p ≥ 1 the inequality holds for every fault
--   - encoding: 1 ≤ i ≤ r with max_i → r ≥ 1 and strengths p_i ≥ 0; reason: the maximum over an empty index set and roots of negative strengths are undefined
-- source:
--   arXiv:2604.05870v1, Lemma 2.4.2, p. 17

import Mathlib
import Definitions.hex_84.hex_2d.Def_FTOneShotEnt_Circuits
import Definitions.hex_e0.hex_76.Def_FTOneShotEnt_Noise
import Definitions.hex_fa.hex_9d.Def_FTOneShotEnt_Moves
open MeasureTheory

namespace FTOneShotEnt

/-- Lemma 2.4.2 (arXiv:2604.05870v1, p. 17), properties of local stochastic Pauli noise on a
depth-`D` circuit on the qubits `V`, with wires `Fin D × V`: (i) noise whose support is contained
in that of local stochastic noise of strength `p` is local stochastic of strength `p`; (ii) local
stochastic noise composed with a permutation of the wires is local stochastic of the same strength;
(iii) the product of `r ≥ 1` possibly dependent local stochastic noises of strengths `p_i` is local
stochastic of strength `r · max_i p_i^{1/r}`. -/
theorem lemma_2_4_2 {V : Type*} [Fintype V] [DecidableEq V] (D : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    (∀ (F F' : Ω → Fault D V) (p : ℝ), IsLocalStochastic μ F p → Measurable F' →
        (∀ ω, (F' ω).supp ⊆ (F ω).supp) → IsLocalStochastic μ F' p) ∧
    (∀ (F : Ω → Fault D V) (p : ℝ) (π : Equiv.Perm (Fin D × V)), IsLocalStochastic μ F p →
        IsLocalStochastic μ (fun ω t v => F ω (π (t, v)).1 (π (t, v)).2) p) ∧
    (∀ (r : ℕ) (hr : 0 < r) (F : Fin r → Ω → Fault D V) (p : Fin r → ℝ),
        (∀ i, 0 ≤ p i) → (∀ i, IsLocalStochastic μ (F i) (p i)) →
        IsLocalStochastic μ (fun ω t v => ∑ i, F i ω t v)
          (r * Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ fun i => p i ^ (1 / (r : ℝ)))) := by sorry

end FTOneShotEnt
