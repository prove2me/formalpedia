-- Prove2me | Theorems.hex_cc.hex_11.Thm_ArcKayles192_PSPACE_QBFH_encCfg_inj
-- name    : ArcKayles192.PSPACE.QBFH.encCfg_inj
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T00:05:54.267154+00:00
-- url     : https://prove2.me/theorems/cc115e88-0974-57f6-b6e8-4818a3de119f
-- title:
--   Injectivity of the fixed-width TM2 configuration code
-- statement:
--   **Injectivity of the fixed-width configuration code.** Let $M$ be a `FinTM2` whose output alphabet is finite and let $P\in\mathbb N$. If two configurations $c,c'$ of $M$ are both good for space $P$ (all stack symbols lie in the finite set $\mathrm{Sym}(M,\cdot)$ of symbols that can ever occur, and the total stack length is at most $P$), then
--
--   $$\mathrm{encCfg}(M,P,c)=\mathrm{encCfg}(M,P,c')\implies c=c'.$$
--
--   This is what makes the $\mathrm{encLen}(M,P)$-bit strings a faithful representation of the space-bounded configurations, so that a run of $M$ can be simulated on bit strings.
-- source:
--   Standard Savitch / Stockmeyer–Meyer reduction from polynomial space to QBF; used for the PSPACE-hardness of Pos CNF cited in Bonnet, Arc Kayles is PSPACE-complete (STOC 2027 #192), §2.2 p.4 ([13] Schaefer 1978)

import Definitions.hex_5f.hex_40.Def_ArcKayles192_PSPACE_QBFH

namespace ArcKayles192.PSPACE.QBFH
open Turing

theorem encCfg_inj (M : FinTM2) [Finite (M.Γ M.k₁)] (P : ℕ) (c c' : CfgT M)
    (hc : Good M P c) (hc' : Good M P c') (h : encCfg M P c = encCfg M P c') : c = c' := by sorry

end ArcKayles192.PSPACE.QBFH
