-- Prove2me | Theorems.hex_7f.hex_c3.Thm_P2M_LateralTheory_E_ProjectiveLineCharts__res_app_6401a63bb7f8
-- name    : P2M_LateralTheory_E_ProjectiveLineCharts__res_app_6401a63bb7f8
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:31:04.987867+00:00
-- url     : https://prove2.me/theorems/7fc3c6fb-5f62-5646-9ba2-6c9104af89d8
-- title:
--   P2 M Lateral Theory E Projective Line Charts  res app 6401a63bb7f8: P2 M Lateral Theory E Projective Line Charts  res app 6401a63bb7f8
-- statement:
--   The P2 M Lateral Theory E Projective Line Charts  res app 6401a63bb7f8 construction uses the P2 M Lateral Theory E Projective Line Charts  res app 6401a63bb7f8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ProjectiveLineTwoAffineChartsPolynomialGenerated.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ProjectiveLineTwoAffineChartsPolynomialGenerated.lean#L27-L30

import Definitions.hex_fe.hex_c4.Def_Development_EtaleCohomology_EtaleSheaves_EmbedNonDeg
import Definitions.hex_60.hex_fa.Def_Development_EtaleCohomology_EtaleSheaves_ProjectiveLineTwoAffineChartsPolynomialGenerated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut LateralTheory.E.GeometricData
open LateralTheory LateralTheory.E LateralTheory.E.ProjectiveLineCharts₂

theorem P2M_LateralTheory_E_ProjectiveLineCharts__res_app_6401a63bb7f8 {X Y : Scheme.{0}} (g : X ⟶ Y) {W W' : Y.Opens} (h : W' ≤ W) (x : Γ(Y, W)) :
    X.presheaf.map (homOfLE (g.preimage_mono h)).op (g.app W x) = g.app W' (Y.presheaf.map (homOfLE h).op x) := by sorry

alias «LateralTheory».«E».«ProjectiveLineCharts₂».«res_app» := P2M_LateralTheory_E_ProjectiveLineCharts__res_app_6401a63bb7f8
