-- Prove2me | Theorems.hex_b8.hex_9e.Thm_DCPFourierNoGo_lemma_3_2
-- name    : DCPFourierNoGo.lemma_3_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:20:14.741592+00:00
-- url     : https://prove2.me/theorems/b89e1e26-b7b2-5a32-8f6f-c45be9e6d5c5
-- title:
--   Lemma 3.2 — distinguishing advantage is at most the trace distance
-- statement:
--   Let $\rho$ and $\sigma$ be quantum states (positive semidefinite, trace one) on the same finite-dimensional space, and let $A$ be any quantum algorithm, of unbounded complexity, with a finite output space $U$. Then the distinguishing advantage of $A$ between $\rho$ and $\sigma$ (Definition 3.1) satisfies
--
--   $$
--   \mathrm{adv}_A(\rho,\sigma)\le\tfrac12\|\rho-\sigma\|_1,
--   $$
--
--   where $\|\cdot\|_1$ is the trace norm (Schatten $1$-norm).
--
--   This lemma turns the trace-norm estimates of the mission into statements about every algorithm.
--
--   Differences from the source:
--   - encoding: "any (even unbounded) algorithm A" → an arbitrary finite-outcome POVM on the input system (published ShadowTomography.QuantumLB.POVM) with the advantage of Definition 3.1; reason: any algorithm (unitaries, ancillas, channels, intermediate measurements, classical post-processing) followed by its output induces such a POVM on its input, and every POVM is such an algorithm; same instances
-- source:
--   Gupte, Ragavan, Zhandry, A Fourier-Label Information-Loss Barrier for Dihedral Coset Algorithms, arXiv:2609.40062v1, Lemma 3.2, p. 7

import Mathlib
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_90.hex_77.Def_ShadowTomography_QuantumLB_POVM
import Definitions.hex_cf.hex_fb.Def_DCPFourierNoGo_Advantage

namespace DCPFourierNoGo

open ShadowTomography.QuantumLB

/-- **Lemma 3.2** (distinguishing advantage is bounded by trace distance;
arXiv:2609.40062v1, p. 7). For any two quantum states `ρ, σ` on a finite-dimensional system and
any (even unbounded) algorithm, modelled as a POVM `P` with a finite output space `U`, the
distinguishing advantage of Definition 3.1 is at most `½‖ρ − σ‖₁`. -/
theorem lemma_3_2 {ι U : Type} [Fintype ι] [DecidableEq ι] [Fintype U]
    (ρ σ : Matrix ι ι ℂ) (hρ : WildeQIT.IsDensityOperator ρ) (hσ : WildeQIT.IsDensityOperator σ)
    (P : POVM U ι) :
    advantage P ρ σ ≤ (1 / 2 : ℝ) * WildeQIT.traceNorm (ρ - σ) := by sorry

end DCPFourierNoGo
