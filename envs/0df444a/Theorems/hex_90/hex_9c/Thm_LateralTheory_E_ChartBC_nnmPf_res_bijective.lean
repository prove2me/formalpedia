-- Prove2me | Theorems.hex_90.hex_9c.Thm_LateralTheory_E_ChartBC_nnmPf_res_bijective
-- name    : LateralTheory.E.ChartBC_nnmPf.res_bijective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:29:54.953851+00:00
-- url     : https://prove2.me/theorems/909c950b-dc2d-55e8-872d-aefb18fa6584
-- title:
--   Chart BC nnm Pf: res bijective
-- statement:
--   The Chart BC nnm Pf construction uses the res bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChartBCNnmPf.lean#L8-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChartBCNnmPf.lean#L8-L13

import Definitions.hex_60.hex_fa.Def_Development_EtaleCohomology_EtaleSheaves_ProjectiveLineTwoAffineChartsPolynomialGenerated
import Definitions.hex_88.hex_0a.Def_Development_EtaleCohomology_EtaleSheaves_ChartBCNnmPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut LateralTheory.E.GeometricData LateralTheory.E.ProjectiveLineCharts₂
open LateralTheory LateralTheory.E LateralTheory.E.ChartBC_nnmPf

theorem LateralTheory.E.ChartBC_nnmPf.res_bijective {X : Scheme.{0}} {U V : X.Opens} (h : U ≤ V) (h' : V ≤ U) :
    Function.Bijective (X.presheaf.map (homOfLE h).op) := by sorry
