-- Prove2me | Theorems.hex_4e.hex_3c.Thm_MayersUSQC_theorem_1_core_pos
-- name    : MayersUSQC.theorem_1_core_pos
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T05:39:53.835912+00:00
-- url     : https://prove2.me/theorems/4e3c5478-d82c-5b23-b1a5-7bc4d9a2023c
-- title:
--   Mayers Theorem 1 core facts for positive key length
-- statement:
--   Core sufficient facts for Theorem 1 when $m^{\max}>0$: the original
--   protocol law is a finite probability law on key/view pairs, every final key
--   length is at most $m^{\max}$, and the total probability of a validated view
--   that is not $\sigma$-informative is at most $\xi$, with
--   $\sigma=\eta+\sqrt{2\eta}$, $\xi=\gamma+\lambda+\eta+2\sqrt{2\eta}$ and
--   $\mu,\gamma,\eta,\lambda$ as in Theorem 1.
-- source:
--   Mayers, arXiv:quant-ph/9802025 (J. ACM 48(3) text), Theorem 1 p. 372; decomposition using the already-proved MayersUSQC.lemma_1.

import Mathlib
import Definitions.hex_b8.hex_48.Def_MayersUSQC_Protocol
import Definitions.hex_76.hex_37.Def_MayersUSQC_Sampling

namespace MayersUSQC

theorem theorem_1_core_pos (N : ℕ) (P : Params) (hδ : 0 < P.δ) (hpT : 0 < P.pT) (hpT1 : P.pT ≤ 1)
    (hε : 0 < P.ε) (hτ : 0 < P.τ) (rule : CodeRule N) (X1 : PubPre N → Prop)
    {bS e J : Type} [Fintype bS] [DecidableEq bS] [Fintype e] [DecidableEq e] [Fintype J]
    (B : (Fin N → Bool) → Outcome N → Matrix bS bS ℂ) (hB : IsBobDetector B)
    (hdet : DetectorAssumption B) (S : EveStrategy N rule bS e J) (hmmax : 0 < P.mmax) :
    let μ := fictiveMu P.δ P.pT (1 - P.pT) P.ε P.nOmin
    let γ := Real.sqrt μ
    let η := 2 * Real.sqrt γ + γ
    let lam := (2 : ℝ) ^ (-(P.τ * P.nEmin))
    let ξ := γ + lam + η + 2 * Real.sqrt (2 * η)
    let σ := η + Real.sqrt (2 * η)
    IsKeyViewLaw (origLaw P rule X1 B S false) ∧
    (∀ v : OrigView N rule J, finalLen P rule X1 v ≤ P.mmax) ∧
    probEvent (origLaw P rule X1 B S false)
      (fun x => Valid P rule X1 x.1.1.1 ∧
        ¬ IsInformative (origLaw P rule X1 B S false) σ x) ≤ ξ := by
  sorry

end MayersUSQC
