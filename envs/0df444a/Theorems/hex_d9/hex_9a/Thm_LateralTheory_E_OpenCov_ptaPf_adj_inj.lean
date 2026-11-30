-- Prove2me | Theorems.hex_d9.hex_9a.Thm_LateralTheory_E_OpenCov_ptaPf_adj_inj
-- name    : LateralTheory.E.OpenCov_ptaPf.adj_inj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:55:35.627162+00:00
-- url     : https://prove2.me/theorems/d99a7938-6c4f-4cee-b55e-9da3810cb1f4
-- title:
--   Open Cov pta Pf: adj inj
-- statement:
--   The Open Cov pta Pf construction uses the adj inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/OpenCovPtaPf.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/OpenCovPtaPf.lean#L16-L18

import Definitions.hex_04.hex_1c.Def_Development_EtaleCohomology_EtaleSheaves_MayerVietorisSequence
import Definitions.hex_53.hex_37.Def_Development_EtaleCohomology_EtaleSheaves_OpenCovPtaPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.OpenCov_ptaPf
variable (R : Type) [CommRing R]

theorem LateralTheory.E.OpenCov_ptaPf.adj_inj {P : PSh} {G : Shv R} (a b : (free R).obj P ⟶ G) (h : adj R a = adj R b) : a = b := by sorry
