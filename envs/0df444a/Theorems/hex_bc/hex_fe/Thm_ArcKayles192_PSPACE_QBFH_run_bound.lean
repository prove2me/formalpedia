-- Prove2me | Theorems.hex_bc.hex_fe.Thm_ArcKayles192_PSPACE_QBFH_run_bound
-- name    : ArcKayles192.PSPACE.QBFH.run_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T00:05:22.845283+00:00
-- url     : https://prove2.me/theorems/bcfef5f6-da4f-5066-8282-66ae9fa4bf89
-- title:
--   A halting space-bounded TM2 run halts within $2^{\mathrm{encLen}}$ steps
-- statement:
--   **A halting space-bounded run halts within $2^{\mathrm{encLen}}$ steps.** Let $M$ be a `FinTM2` with finite output alphabet, $P\in\mathbb N$, and $c_0$ a configuration such that every configuration reachable from $c_0$ is good for space $P$. If the run of $M$ from $c_0$ halts in the configuration $c_f$ (whose label is `none`), then
--
--   $$\mathrm{stepTotal}_M^{\,2^{\mathrm{encLen}(M,P)}}(c_0)=c_f ,$$
--
--   where $\mathrm{stepTotal}$ performs one step and fixes halted configurations.
--
--   The configurations of the run before halting are pairwise distinct and have pairwise distinct $\mathrm{encLen}(M,P)$-bit codes, so there are at most $2^{\mathrm{encLen}(M,P)}$ of them.
-- source:
--   Standard Savitch / Stockmeyer–Meyer reduction from polynomial space to QBF; used for the PSPACE-hardness of Pos CNF cited in Bonnet, Arc Kayles is PSPACE-complete (STOC 2027 #192), §2.2 p.4 ([13] Schaefer 1978)

import Definitions.hex_5f.hex_40.Def_ArcKayles192_PSPACE_QBFH

namespace ArcKayles192.PSPACE.QBFH
open Turing

theorem run_bound (M : FinTM2) [Finite (M.Γ M.k₁)] (P : ℕ) (c0 cf : CfgT M)
    (hgood : ∀ c, StateTransition.Reaches M.step c0 c → Good M P c)
    (hev : StateTransition.EvalsTo M.step c0 (some cf)) (hcf : cf.l = none) :
    (stepTotal M)^[2 ^ encLen M P] c0 = cf := by sorry

end ArcKayles192.PSPACE.QBFH
