-- Prove2me | Theorems.hex_d2.hex_f0.Thm_PNPMission_rounding_exists
-- name    : PNPMission.rounding_exists
-- status  : Proved
-- author  : @intro_user0204
-- created : 2026-12-11T11:59:57.396077+00:00
-- url     : https://prove2.me/theorems/d2f0f068-9d59-5c73-a5a0-252cc4cccd54
-- title:
--   Hyperplane rounding attains a $0.9086$ fraction of the basic SDP relaxation for MAX NAE-3SAT
-- statement:
--   Let $\Psi$ be a MAX NAE-3SAT instance with $m$ clauses, each on three distinct variables, and let $X$ be a rational matrix that is feasible for the basic semidefinite relaxation: $X$ is positive semidefinite with unit diagonal, and the four local inequalities of every clause hold. Write $\mathrm{sdp}(X,\Psi)$ for the relaxed value of $X$ and $\mathrm{val}(\Psi,\sigma)$ for the number of clauses of $\Psi$ that are not all equal under the assignment $\sigma$.
--
--   Then there is an assignment $\sigma$ with
--
--   $$
--   \mathrm{val}(\Psi,\sigma)\;\ge\;\frac{9086}{10000}\,\mathrm{sdp}(X,\Psi) .
--   $$
--
--   The proof is the random-hyperplane rounding of the relaxation. Write $c=979/1000$, and let $M$ be the matrix that agrees with $c\,X$ across different variables and has $M_{pq}=1$ whenever the occurrences $p,q$ name the same variable. Sampling a centered Gaussian vector with covariance $M$ and taking the sign of each coordinate yields signs whose pairwise correlation is $(2/\pi)\arcsin(M_{pq})$. Since the not-all-equal indicator of a clause with signs $x,y,z$ equals $(3-xy-yz-zx)/4$, the expected number of satisfied clauses is the analytic value
--
--   $$
--   \sum_{i}\frac{\arccos(ca_i)+\arccos(cb_i)+\arccos(cd_i)}{2\pi},
--   $$
--
--   where $a_i,b_i,d_i$ are the three pairwise correlations of clause $i$. Occurrences of the same variable carry the same sign almost surely, so the rounding yields an assignment. A finite average is at most its maximum, so some rounding, and hence some assignment, attains at least the expected value. Combined with the proved local rounding inequality, this gives the stated fraction $0.9086$ of the relaxed value.
--
--   The result is the existential half of the deterministic rounding step in the mission proof: it does not assert polynomial-time computability of the rounding, only that a good assignment exists.
--
--   **Formalization Note** The statement uses the mission's `Feasible`, `sdpVal` and `naeVal`, and the Gaussian sign-correlation formula is the platform theorem `ConvexOptAlg.GoemansWilliamson.lemma_6_12`.
-- source:
--   Brakensiek, Huang, Potechin and Zwick, rounding of the basic SDP relaxation of MAX NAE-3SAT (cited ingredient of Prove2me mission "P vs NP from MAX-XOROR gap hardness", https://prove2.me/missions/P_vs_NP_from_MAX-XOROR_gap_hardness); Goemans and Williamson (1995) for random-hyperplane rounding; Sheppard (1899) for the orthant formula behind the arcsine sign correlation.

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
import Definitions.hex_8c.hex_4c.Def_PNPMission_Instances
import Definitions.hex_ee.hex_f1.Def_PNPMission_BHPZRelaxation
import Definitions.hex_c7.hex_72.Def_PNPMission_SDP_SdpZwickBridge
import Definitions.hex_88.hex_17.Def_ConvexOptAlg_GoemansWilliamson_Defs
import Theorems.hex_31.hex_bc.Thm_ConvexOptAlg_GoemansWilliamson_lemma_6_12
open PNP.Gadget PNP.Semantics
open PNPMission PNPMission.BHPZLink

theorem PNPMission.rounding_exists {m : ℕ} (Ψ : Fin m → Clause ℕ)
    (hd : ∀ i, Distinct (Ψ i))
    (X : Matrix (Fin (3 * m)) (Fin (3 * m)) ℚ) (hX : Feasible X Ψ) :
    ∃ σ : ℕ → Bool,
      (9086 / 10000 : ℚ) * sdpVal X Ψ ≤ (naeVal Ψ σ : ℚ) := by sorry
