-- Prove2me | Theorems.hex_79.hex_81.Thm_SecondBestMatch_edgeRankRegion_downSet
-- name    : SecondBestMatch.edgeRankRegion_downSet
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:21:29.65013+00:00
-- url     : https://prove2.me/theorems/798137ed-68c1-5f25-8eaa-9cb2b2398c5e
-- title:
--   The rank-space first-best selection region is a measurable down-set
-- statement:
--   Fix an instance with priors on $[0,1]$, an injective tie-breaking rank on $\mathcal F$ defining the tie-broken first-best matching $M^*$, an edge $e=(i,j)$ and the reports $\boldsymbol t_{-ij}$ of all other agents. Let $Q_i$ be buyer $i$'s upper-tail quantile function and $Q_j$ seller $j$'s lower-tail quantile function. The rank-space selection region
--   $$\mathcal D=\{(\rho,\sigma)\in(0,1)^2 : e\in M^*(Q_i(\rho),Q_j(\sigma),\boldsymbol t_{-ij})\}$$
--   is a Borel set and a down-set of $(0,1)^2$: if $(\rho,\sigma)\in\mathcal D$, $0<\rho'\le\rho$ and $0<\sigma'\le\sigma$, then $(\rho',\sigma')\in\mathcal D$.
--
--   The down-set property is what makes the Beta contraction $\mathcal D_Z\subseteq\mathcal D$ of Section 4.2 well defined, and it underlies the monotonicity of $q^\alpha$ (Lemma 4.8).
-- source:
--   Bei–Li–Wu–Zhou, Second-Best Gains from Trade in Matching Markets, arXiv:2609.18724 (STOC 2027 submission #466, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/466.pdf), §4.1 p.13 ('The region D is a down-set. Indeed, decreasing ρ weakly increases the buyer value, while decreasing σ weakly decreases the seller cost')

import Mathlib
import Definitions.hex_67.hex_7c.Def_MatchingGFT_TightE_Market
import Definitions.hex_69.hex_54.Def_MatchingGFT_TightE_Regions
import Definitions.hex_1c.hex_7d.Def_SecondBestMatch_IsUnitMarket
import Definitions.hex_04.hex_c4.Def_SecondBestMatch_edgeRankRegion

open MeasureTheory Set MatchingGFT.TightE

namespace SecondBestMatch

/-- The first-best selection region of an edge in rank space is a measurable down-set of
`(0, 1)²` (§4.1, p.13). -/
theorem edgeRankRegion_downSet {B S : Type*} [DecidableEq B] [DecidableEq S]
    (m : Market B S) (hm : IsUnitMarket m) (rank : Finset (B × S) → ℕ) (hrank : IsTieOrder m rank)
    (e : B × S) (t : Profile B S) : IsRankDownSet (edgeRankRegion m rank e t) := by sorry

end SecondBestMatch
