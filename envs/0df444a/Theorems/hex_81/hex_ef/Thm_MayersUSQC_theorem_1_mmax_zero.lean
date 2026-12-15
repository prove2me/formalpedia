-- Prove2me | Theorems.hex_81.hex_ef.Thm_MayersUSQC_theorem_1_mmax_zero
-- name    : MayersUSQC.theorem_1_mmax_zero
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T05:40:15.475199+00:00
-- url     : https://prove2.me/theorems/81ef423a-47af-553b-9f39-dc8fa54a3b19
-- title:
--   Mayers Theorem 1 boundary branch mmax = 0
-- statement:
--   The $m^{\max}=0$ boundary branch of Theorem 1: when no key bits are
--   allowed, the privacy sum of the original protocol law is at most
--   $\sigma/\ln 2 + 0\cdot\xi$, with the same expressions for $\mu,\gamma,\eta,
--   \lambda,\sigma,\xi$ as in Theorem 1.
-- source:
--   Mayers, arXiv:quant-ph/9802025 (J. ACM 48(3) text), Theorem 1 p. 372; decomposition using the already-proved MayersUSQC.lemma_1.

import Mathlib
import Definitions.hex_b8.hex_48.Def_MayersUSQC_Protocol
import Definitions.hex_76.hex_37.Def_MayersUSQC_Sampling

namespace MayersUSQC

theorem theorem_1_mmax_zero (N : ℕ) (P : Params) (hδ : 0 < P.δ) (hpT : 0 < P.pT) (hpT1 : P.pT ≤ 1)
    (hε : 0 < P.ε) (hτ : 0 < P.τ) (rule : CodeRule N) (X1 : PubPre N → Prop)
    {bS e J : Type} [Fintype bS] [DecidableEq bS] [Fintype e] [DecidableEq e] [Fintype J]
    (B : (Fin N → Bool) → Outcome N → Matrix bS bS ℂ) (hB : IsBobDetector B)
    (hdet : DetectorAssumption B) (S : EveStrategy N rule bS e J) (hmmax0 : P.mmax = 0) :
    let μ := fictiveMu P.δ P.pT (1 - P.pT) P.ε P.nOmin
    let γ := Real.sqrt μ
    let η := 2 * Real.sqrt γ + γ
    let lam := (2 : ℝ) ^ (-(P.τ * P.nEmin))
    let ξ := γ + lam + η + 2 * Real.sqrt (2 * η)
    let σ := η + Real.sqrt (2 * η)
    privacySum (origLaw P rule X1 B S false) ≤ σ / Real.log 2 + (P.mmax : ℝ) * ξ := by
  sorry

end MayersUSQC
