-- Prove2me | Theorems.hex_77.hex_4d.Thm_LateralTheory_EWeil_ContinCut_evk_anti
-- name    : LateralTheory.EWeil.ContinCut.evk_anti
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:29:38.200544+00:00
-- url     : https://prove2.me/theorems/774d3050-5e4d-521b-a4e7-ecff7d58f324
-- title:
--   Contin Cut: evk anti
-- statement:
--   The Contin Cut construction uses the evk anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/ContinCut.lean#L35-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/ContinCut.lean#L35-L45

import Definitions.hex_5a.hex_0a.Def_Development_EtaleCohomology_WeilConjectures_CurveCut
import Definitions.hex_4d.hex_c6.Def_Development_EtaleCohomology_WeilConjectures_ContinCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC GlobalTheory.Et
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp)
open LateralTheory LateralTheory.EWeil LateralTheory.EWeil.ContinCut
universe u v

theorem LateralTheory.EWeil.ContinCut.evk_anti (l : ℕ) [Fact l.Prime] (E : Spc) (n i : ℤ) : Antitone fun k => LinearMap.ker (evk l E n i k) := by sorry
