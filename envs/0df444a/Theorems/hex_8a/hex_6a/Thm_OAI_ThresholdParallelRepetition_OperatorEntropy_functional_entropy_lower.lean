-- Prove2me | Theorems.hex_8a.hex_6a.Thm_OAI_ThresholdParallelRepetition_OperatorEntropy_functional_entropy_lower
-- name    : OAI.ThresholdParallelRepetition.OperatorEntropy.functional_entropy_lower
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T11:01:48.096107+00:00
-- url     : https://prove2.me/theorems/8a6aeab8-7aad-44a6-a897-bafdf6dfb8d5
-- title:
--   Entropy lower bound for positive subunital functionals: $-\Phi(A\log A)\le\eta(\Phi(A))$
-- statement:
--   Let $n$ be a finite index set and let $\Phi:\mathbb{C}^{n\times n}\to\mathbb{R}$ be a real-linear map such that $\Phi(S)\ge0$ for every positive semidefinite $S$ and $\Phi(I)\le1$. Let $\eta(t)=-t\log t$ (with $\eta(0)=0$) and, for a positive semidefinite $A=\sum_i\lambda_iu_iu_i^*$, let $A\log A=\sum_i\lambda_i\log\lambda_i\,u_iu_i^*$ be defined by functional calculus. Then for every positive semidefinite $A\in\mathbb{C}^{n\times n}$,
--
--   $$
--   -\Phi(A\log A)\;\le\;\eta\bigl(\Phi(A)\bigr)=-\Phi(A)\log\Phi(A).
--   $$
--
--   This is a noncommutative Jensen inequality: evaluating the operator entropy under a positive subunital functional yields at most the scalar entropy of the evaluated operator. For instance, with $\Phi(S)=\operatorname{Re}\operatorname{tr}(\rho S)$ for a positive semidefinite $\rho$ with $\operatorname{tr}\rho\le1$ it bounds $-\operatorname{tr}(\rho\,A\log A)$ by $\eta(\operatorname{tr}(\rho A))$; in this development it is applied to quadratic forms $S\mapsto\operatorname{Re}\langle v,(S\otimes B)v\rangle$ of a bipartite vector with a fixed effect $B$ on the other factor.
--
--   **Formalization Note** $\Phi$ has type `Matrix n n ℂ →ₗ[ℝ] ℝ`, so it is defined and real-linear on all complex matrices, while positivity is assumed only on positive semidefinite ones. $A\log A$ is `effectEntropy A := cfc (fun t : ℝ => t * Real.log t) A`, and $\eta$ is `Real.negMulLog`.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Probability/EntangledGames/RelativeEntropy.lean#L159-L185

import Mathlib
import Definitions.hex_37.hex_a8.Def_EntangledGames
import Definitions.hex_18.hex_f6.Def_OAI_Probability_EntangledGames_Basic
import Definitions.hex_f2.hex_91.Def_OAI_Probability_EntangledGames_Resolvent
import Definitions.hex_bc.hex_d7.Def_OAI_Probability_EntangledGames_SpectralEntropy
import Definitions.hex_b2.hex_14.Def_OAI_Probability_EntangledGames_Purification
import Definitions.hex_31.hex_ad.Def_OAI_Probability_EntangledGames_MeasurementTransport
import Definitions.hex_7e.hex_8d.Def_OAI_Probability_EntangledGames_HilbertSchmidt
import Definitions.hex_d3.hex_de.Def_OAI_Probability_EntangledGames_SpectralBins
import Definitions.hex_41.hex_0b.Def_OAI_Probability_EntangledGames_CoherentFilters
import Definitions.hex_74.hex_ac.Def_OAI_Probability_EntangledGames_SamplingStrategy
import Definitions.hex_9e.hex_35.Def_OAI_Probability_EntangledGames_CorrelatedSampling
import Definitions.hex_47.hex_b9.Def_OAI_Probability_EntangledGames_FiniteProbability
import Definitions.hex_da.hex_9c.Def_OAI_Probability_EntangledGames_RelativeEntropy

open OAI OAI.ThresholdParallelRepetition OAI.ThresholdParallelRepetition.OperatorEntropy
universe u_ι u_α u_β u_n u_m
open scoped BigOperators ComplexOrder MatrixOrder
open Matrix
open Resolvent QuantumSampling
variable {n : Type u_n} [Fintype n] [DecidableEq n]

theorem OAI.ThresholdParallelRepetition.OperatorEntropy.functional_entropy_lower (Φ : Matrix n n ℂ →ₗ[ℝ] ℝ)
    (hΦ : ∀ A : Matrix n n ℂ, A.PosSemidef → 0 ≤ Φ A)
    (hmass : Φ 1 ≤ 1) {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    -Φ (effectEntropy A) ≤ Real.negMulLog (Φ A) := by sorry
