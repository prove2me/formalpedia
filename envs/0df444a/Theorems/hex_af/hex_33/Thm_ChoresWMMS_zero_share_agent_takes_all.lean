-- Prove2me | Theorems.hex_af.hex_33.Thm_ChoresWMMS_zero_share_agent_takes_all
-- name    : ChoresWMMS.zero_share_agent_takes_all
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:53:08.221684+00:00
-- url     : https://prove2.me/theorems/af33d98d-2b54-5714-8f05-440ed0e6ebfc
-- title:
--   If $\mathrm{WMMS}_i=0$, giving all chores to $i$ is an exact WMMS allocation
-- statement:
--   An agent with zero share can take every chore.
--
--   Let $I=(N,M,w,v)$ be a valid instance (positive weights, nonnegative costs). If some agent $i$ has weighted maximin share $\mu_i=\mathrm{WMMS}_i=0$, then the allocation that gives **every** chore to agent $i$ (and nothing to anyone else) is an exact WMMS allocation:
--   $$
--   v_j(A_j)\le\mathrm{WMMS}_j\qquad\text{for every agent } j .
--   $$
--
--   In the source this is the degenerate case set aside before the normalization of Lemma 3.3. A zero makespan with positive bin weights permits no positive-cost item, so every chore costs agent $i$ nothing. Every other agent receives the empty bundle. Consequently one may assume $\mu_i>0$ for all agents whenever ratios $w_iv_i(h)/\mu_i$ are used.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), Section 3, pp. 3–4: 'if v_i(M) = 0 for some agent i, assigning all chores to this agent and leaving the other agents with empty bundles yields an exact WMMS allocation' and 'If µ_i = 0 for some agent, every item costs zero to her ... Assigning all chores to that agent solves the instance.'

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem zero_share_agent_takes_all {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : Instance N M) (hI : I.Valid) (i : N) (h0 : WMMS I i = 0) :
    IsApproxWMMS I 1 (fun _ => i) := by sorry

end ChoresWMMS
