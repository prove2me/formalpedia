-- Prove2me | Theorems.hex_56.hex_61.Thm_AmortizedEnt_lemma_25
-- name    : AmortizedEnt.lemma_25
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:11:36.59358+00:00
-- url     : https://prove2.me/theorems/5661ee6d-a435-58da-8cfe-431841ebad12
-- title:
--   Lemma 25 — $\sum_xp_X(x)E(\rho^x)\le E(\rho)+I(X;AB)\le E(\rho)+H(X)$ for $E_R$ and $R$
-- statement:
--   Let $E$ be either $E_R$ or $R$, $\{p_X(x),\rho^x_{AB}\}$ a finite ensemble of states and $\rho_{AB}=\sum_xp_X(x)\rho^x_{AB}$. Then
--   $$\sum_xp_X(x)E(A;B)_{\rho^x}\le E(A;B)_\rho+I(X;AB)_\rho\le E(A;B)_\rho+H(X),$$
--   where $I(X;AB)$ is computed on $\rho_{XAB}=\sum_xp_X(x)|x\rangle\langle x|\otimes\rho^x_{AB}$ and $H(X)$ is the Shannon entropy of $p_X$ (bits).
--
--   Differences from the source:
--   - encoding: "E refers to either E_R or R" → a hypothesis E = relEntEnt ∨ E = rains; reason: one statement covering both measures
--   - reading: I(X;AB)_ρ → I(X;AB) of the classical–quantum state ρ_XAB = Σ_x p_X(x)|x⟩⟨x| ⊗ ρ^x_AB; reason: the lemma's ρ_AB has no X system; the proof (Lemmas 23–24) uses ρ_XAB
--   - encoding: values in [0, +∞] (entanglement quantities, capacities) → EReal; reason: Lean convention; the same values
-- source:
--   E. Kaur, M. M. Wilde, Amortized entanglement of a quantum channel and approximately teleportation-simulable channels, arXiv:1707.07721v3, Lemma 25, p. 28 (PDF p. 28)

import Mathlib
import Definitions.hex_3c.hex_bf.Def_AmortizedEnt_EntMeasure

open Matrix
open scoped Kronecker ComplexOrder

namespace AmortizedEnt

/-- **Lemma 25** (arXiv:1707.07721v3, p. 28, Eqs. (A.24)–(A.25)). For `E` the relative entropy of
entanglement or the Rains relative entropy, an ensemble `{p_X(x), ρ^x_{AB}}` and
`ρ_{AB} = ∑_x p_X(x) ρ^x_{AB}`:
`∑_x p_X(x) E(A;B)_{ρ^x} ≤ E(A;B)_ρ + I(X;AB)_ρ ≤ E(A;B)_ρ + H(X)`, where `I(X;AB)` is evaluated on
the classical–quantum state `ρ_{XAB} = ∑_x p_X(x)|x⟩⟨x| ⊗ ρ^x_{AB}` and `H(X)` is the Shannon
entropy of `p_X`. -/
theorem lemma_25 {X A B : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (E : BipFun) (hE : E = relEntEnt ∨ E = rains)
    (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (ρx : X → Matrix (A × B) (A × B) ℂ) (hρx : ∀ x, WildeQIT.IsDensityOperator (ρx x)) :
    ∑ x, (p x : EReal) * E.val (ρx x) ≤
        E.val (∑ x, (p x : ℂ) • ρx x) +
          (mutualInfo (Matrix.of fun (r s : X × (A × B)) =>
            if r.1 = s.1 then (p r.1 : ℂ) * ρx r.1 r.2 s.2 else 0) : EReal) ∧
      ∑ x, (p x : EReal) * E.val (ρx x) ≤
        E.val (∑ x, (p x : ℂ) • ρx x) + (shannonEntropy p : EReal) := by sorry

end AmortizedEnt
