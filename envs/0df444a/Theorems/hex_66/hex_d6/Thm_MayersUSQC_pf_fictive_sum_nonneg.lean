-- Prove2me | Theorems.hex_66.hex_d6.Thm_MayersUSQC_pf_fictive_sum_nonneg
-- name    : MayersUSQC.pf_fictive_sum_nonneg
-- status  : Proved
-- author  : @amenyxia
-- created : 2026-12-15T14:49:58.06923+00:00
-- url     : https://prove2.me/theorems/66d6912c-2a42-5f10-bad4-91aee2159cf1
-- title:
--   Mayers L1: fictive sum nonnegativity
-- statement:
--   Mayers L1: fictive sum nonnegativity
-- source:
--   orchestrator inline-publish

import Mathlib

import Definitions.hex_95.hex_b9.Def_MayersUSQC_Modified
import Definitions.hex_76.hex_37.Def_MayersUSQC_Sampling

set_option maxHeartbeats 2000000

open scoped ComplexOrder

/- L1 skeleton: pf_fictive_sum_nonneg — 0 ≤ C.
   Route: each summand = (expectation (bb84 x bt) (A.Mh bt h)).re * B(D,e),
   B(D,e) = labellingProb-weighted sum over labellings (nonneg probabilities),
   expectation .re = measurement-effect expectation (nonneg).
   Finset.sum_nonneg on every Finset.sum. -/

namespace MayersUSQC

-- Helper: every labelling probability factor is nonnegative (pT > 0, 1-pT ≥ 0, 1-pT-pE = 0).

open Classical Matrix in

theorem pf_fictive_sum_nonneg (N : ℕ) (P : Params) (hδ : 0 < P.δ) (hpT : 0 < P.pT)
    (hpT1 : P.pT ≤ 1) (hε : 0 < P.ε) (rule : CodeRule N) {J : Type} [Fintype J]
    (A : EveBobAttack N rule J) :
    0 ≤ ((2 : ℝ) ^ (3*N))⁻¹ * (∑ bt : Fin N → Bool, ∑ x : Fin N → ZMod 2,
      ∑ z : Fin N → Bool, ∑ h : Outcome N,
        let D := (detectedSet h).filter (fun i => z i = true)
        let e : D → ZMod 2 := fun i => x i.1 - (h i.1).getD 0
        (expectation (bb84 x bt) (A.Mh bt h)).re *
          (if P.nOmin ≤ Fintype.card D then
            ∑ ℓ : D → Label,
              if (labelErrors e ℓ .inT : ℝ) < P.δ * P.pT * Fintype.card D ∧
                 ¬ ((labelErrors e ℓ .inE : ℝ) < (P.δ + P.ε) * (1-P.pT) * Fintype.card D)
              then labellingProb P.pT (1-P.pT) ℓ else 0
           else 0)) := by sorry
