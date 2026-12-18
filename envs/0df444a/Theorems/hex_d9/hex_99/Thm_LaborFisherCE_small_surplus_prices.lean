-- Prove2me | Theorems.hex_d9.hex_99.Thm_LaborFisherCE_small_surplus_prices
-- name    : LaborFisherCE.small_surplus_prices
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:12:43.279496+00:00
-- url     : https://prove2.me/theorems/d999ae3f-2266-5238-85ac-1713ac46267d
-- title:
--   Exact prices from supported flows with small task surpluses
-- statement:
--   Consider a linear labor market with positive, balanced, integral endowments and nonnegative unit values and costs. At positive prices $p$, let nonnegative spending and earning exhaust the agents' endowments. Suppose spending is supported on maximum bang-per-buck tasks and earning on minimum pain-per-buck tasks. Write $\Delta_\ell$ for spending minus earning on task $\ell$. Then
--   $$
--   \bigl(\forall\ell,\ \Delta_\ell<1/k\bigr)\quad\Longrightarrow\quad p\text{ is a competitive equilibrium price vector}.
--   $$
--   This is the extraction criterion used in Lemma 6. Only surpluses on the spending side need an upper bound, since these are the losses relevant to the flow cut.
-- source:
--   Chaudhury, Kroer, Mehta, Nan and Yang, https://arxiv.org/pdf/2606.15060v1, Section 4.2, p. 15, Lemma 6 and its proof (flow criterion before Theorem 2).

import Definitions.hex_e7.hex_1d.Def_LaborFisherCE_Algorithm1
open LaborFisherCE Finset

theorem LaborFisherCE.small_surplus_prices {n m k} (M : LinearMarket n m k) (hM : M.Standing)
    (hi : M.IntegralEndowments) (s : AlgState n m k) (hp : ∀ l, 0 < s.p l)
    (hn : ∀ i l, 0 ≤ s.b i l) (he : ∀ j l, 0 ≤ s.e j l)
    (hb : ∀ i, ∑ l, s.b i l = M.B i) (hw : ∀ j, ∑ l, s.e j l = M.E j)
    (hsb : ∀ i l, 0 < s.b i l → IsMBB M.v s.p i l)
    (hse : ∀ j l, 0 < s.e j l → IsMPB M.c s.p l j)
    (hsmall : ∀ l, surplus s.b s.e l < 1/(k:ℝ)) : M.IsCEPrice s.p := by sorry
