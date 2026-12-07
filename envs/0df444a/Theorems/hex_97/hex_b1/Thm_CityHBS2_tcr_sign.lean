-- Prove2me | Theorems.hex_97.hex_b1.Thm_CityHBS2_tcr_sign
-- name    : CityHBS2.tcr_sign
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-06T17:04:06.574587+00:00
-- url     : https://prove2.me/theorems/97b1850f-6634-5fe6-ab76-ca5fefbbd3a6
-- title:
--   Hash-and-sign with target-collision-resistant hashing
-- statement:
--   Let $S$ be a one-time signature scheme, $H : K\times M\to Y$ a keyed hash with $K$ finite and nonempty, and $e : K\times Y\to \mathrm{Msg}_S$ injective. The scheme `tcrSign` samples a hash key $\kappa$ with the one-time key and signs $m$ by $(\kappa, \mathrm{Sign}_S(e(\kappa, H_\kappa(m))))$. For every one-time forger $\mathcal{A}$,
--
--   $$\mathrm{Adv}^{\mathrm{ots}}_{\mathrm{tcrSign}}(\mathcal{A}) \le \mathrm{Adv}^{\mathrm{ots}}_S(\mathcal{B}_{\mathcal{A}}) + \mathrm{Adv}^{\mathrm{tcr}}_H(\mathcal{C}_{\mathcal{A}}),$$
--
--   with the fixed reductions `tcrOtsRed` and `tcrRed`; the target-collision finder commits to its target before seeing the key. This is the domain-extension lemma for one-time signatures via target-collision-resistant (universal one-way) hashing (Naor–Yung 1989; Bellare–Rogaway 1997).
-- source:
--   https://doi.org/10.1145/73007.73011

import Definitions.hex_58.hex_65.Def_CityHBS2
import Mathlib

open CityHBS

namespace CityHBS2

theorem tcr_sign (S : OTS) {K M Y : Type} [Fintype K] [Nonempty K] (H : K → M → Y)
    (e : K × Y → S.Msg) (he : Function.Injective e) (A : OTForger (tcrSign S H e)) :
    advOTS (tcrSign S H e) A ≤ advOTS S (tcrOtsRed S H e A) + advTCR H (tcrRed S H e A) := by sorry

end CityHBS2
