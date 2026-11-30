-- Prove2me | Theorems.hex_ce.hex_c9.Thm_SecondBestMatch_finiteSupport_ae_integrable
-- name    : SecondBestMatch.finiteSupport_ae_integrable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:21:09.651129+00:00
-- url     : https://prove2.me/theorems/cec90084-caf6-57fe-bb3d-20748e996d60
-- title:
--   Finite-support priors: support profiles a.s. and every function integrable
-- statement:
--   Let $\mathcal I$ be an instance whose priors are probability measures on $[0,1]$ with finite support, and let $\pi$ be the product prior on type profiles $\boldsymbol t=(\boldsymbol v,\boldsymbol c)$. Then:
--
--   1. $\pi$-almost every profile is a support profile (every coordinate is an atom of its prior) and lies in $[0,1]^K$;
--   2. every real-valued function $f$ of the profile is $\pi$-integrable.
--
--   Thus for finite-support priors every expectation $\mathbb E_{\boldsymbol t\sim\pi}[f(\boldsymbol t)]$ is the finite sum $\sum_{\boldsymbol t}\pi(\{\boldsymbol t\})f(\boldsymbol t)$ over support profiles, as in the finite-support program of Section 3.2; no measurability of $f$ is needed.
-- source:
--   Bei–Li–Wu–Zhou, Second-Best Gains from Trade in Matching Markets, arXiv:2609.18724 (STOC 2027 submission #466, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/466.pdf), §3.2 p.10 (finite type space; expectations are finite sums)

import Mathlib
import Definitions.hex_67.hex_7c.Def_MatchingGFT_TightE_Market
import Definitions.hex_1c.hex_7d.Def_SecondBestMatch_IsUnitMarket
import Definitions.hex_63.hex_48.Def_SecondBestMatch_IsFiniteSupportMarket
import Definitions.hex_06.hex_8b.Def_SecondBestMatch_IsSupportProfile
import Definitions.hex_d4.hex_18.Def_SecondBestMatch_InUnitCube

open MeasureTheory Set MatchingGFT.TightE

namespace SecondBestMatch

/-- For finite-support priors on `[0, 1]`, almost every type profile is a support profile in
`[0, 1]^K`, and every real function of the profile is integrable (the expectation is a finite
sum). -/
theorem finiteSupport_ae_integrable {B S : Type*} [Fintype B] [Fintype S] (m : Market B S)
    (hm : IsUnitMarket m) (hfs : IsFiniteSupportMarket m) :
    (∀ᵐ t ∂typeMeasure m, IsSupportProfile m t ∧ InUnitCube t) ∧
      ∀ f : Profile B S → ℝ, Integrable f (typeMeasure m) := by sorry

end SecondBestMatch
