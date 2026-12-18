-- Prove2me | Theorems.hex_74.hex_29.Thm_BeyondLowerQuota_corollary_18_pav_slav_adams_uq_or_ejr
-- name    : BeyondLowerQuota.corollary_18_pav_slav_adams_uq_or_ejr
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:08:29.748218+00:00
-- url     : https://prove2.me/theorems/7429a6ec-85dd-5b12-919f-9b9fdd0e3a19
-- title:
--   Corollary 18 — PAV, SLAV and Adams-AV committees satisfy UQ or EJR+
-- statement:
--   On every instance, every committee selected by PAV, by SLAV, or by Adams-AV satisfies UQ or EJR+.
--
--   Differences from the source: none.
-- source:
--   Baychkov, Lackner, Maly, Nardi, Peters, Beyond Lower Quota: Avoiding Overrepresentation in Multi-Winner Voting, arXiv:2606.19968v1, Corollary 18, printed p. 16 (PDF p. 17)

import Mathlib
import Definitions.hex_08.hex_c2.Def_BeyondLowerQuota_Thiele
import Definitions.hex_2e.hex_05.Def_BeyondLowerQuota_QuotaAxioms

namespace BeyondLowerQuota

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

/-- **Corollary 18** (arXiv:2606.19968v1, printed p. 16, PDF p. 17). Any committee selected by PAV,
SLAV, or Adams-AV satisfies either UQ or EJR+. -/
theorem corollary_18_pav_slav_adams_uq_or_ejr (E : Election V C) (W : Finset C)
    (hW : W ∈ E.pav ∨ W ∈ E.slav ∨ W ∈ E.adamsAV) : E.UQ W ∨ E.EJRPlus W := by sorry

end BeyondLowerQuota
