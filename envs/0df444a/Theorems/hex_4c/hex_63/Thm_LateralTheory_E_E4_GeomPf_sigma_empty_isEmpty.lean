-- Prove2me | Theorems.hex_4c.hex_63.Thm_LateralTheory_E_E4_GeomPf_sigma_empty_isEmpty
-- name    : LateralTheory.E.E4.GeomPf.sigma_empty_isEmpty
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T08:57:03.14948+00:00
-- url     : https://prove2.me/theorems/4c63b5b5-c35e-5ec0-ac20-20e07390d082
-- title:
--   Geom Pf: sigma empty is Empty
-- statement:
--   The Geom Pf construction uses the sigma empty is Empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCompGeomPf.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCompGeomPf.lean#L9-L11

import Definitions.hex_d2.hex_3e.Def_Development_EtaleCohomology_EtaleSheaves_LeafCompPf
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_10.hex_b1.Def_Development_EtaleCohomology_EtaleSheaves_LeafCompGeomPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite Topology TopologicalSpace
open LateralTheory LateralTheory.E LateralTheory.E.E4 LateralTheory.E.E4.GeomPf

theorem LateralTheory.E.E4.GeomPf.sigma_empty_isEmpty (Z : Fin 0 → Scheme.{0}) : IsEmpty (∐ Z : Scheme.{0}) := by sorry
