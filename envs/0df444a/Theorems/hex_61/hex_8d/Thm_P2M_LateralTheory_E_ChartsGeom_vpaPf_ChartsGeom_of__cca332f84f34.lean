-- Prove2me | Theorems.hex_61.hex_8d.Thm_P2M_LateralTheory_E_ChartsGeom_vpaPf_ChartsGeom_of__cca332f84f34
-- name    : P2M_LateralTheory_E_ChartsGeom_vpaPf_ChartsGeom_of__cca332f84f34
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:06:49.934181+00:00
-- url     : https://prove2.me/theorems/618dabfe-ad4a-5bfd-bc6a-d6823806bea8
-- title:
--   P2 M Lateral Theory E Charts Geom vpa Pf Charts Geom of  cca332f84f34: P2 M Lateral Theory E Charts Geom vpa Pf Charts Geom of  cca332f84f34
-- statement:
--   The P2 M Lateral Theory E Charts Geom vpa Pf Charts Geom of  cca332f84f34 construction uses the P2 M Lateral Theory E Charts Geom vpa Pf Charts Geom of  cca332f84f34 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChartsGeomVpaPf.lean#L100-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChartsGeomVpaPf.lean#L100-L103

import Definitions.hex_bb.hex_48.Def_Development_EtaleCohomology_EtaleSheaves_FibreIdem
import Definitions.hex_69.hex_c8.Def_Development_EtaleCohomology_EtaleSheaves_ChartsGeomVpaPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut LateralTheory.E.StandardEtaleChartsIdempotentGluing LateralTheory.E.StdChartsProof
open LateralTheory LateralTheory.E LateralTheory.E.ChartsGeom_vpaPf
variable {A K : Type} [CommRing A] [IsLocalRing A] [Field K] [Algebra A K]

theorem P2M_LateralTheory_E_ChartsGeom_vpaPf_ChartsGeom_of__cca332f84f34 (hG : GeoData) (hC : CoverOfData) : LateralTheory.E.StdChartsProof.ChartsGeom := by sorry

alias «LateralTheory».«E».«ChartsGeom_vpaPf».«ChartsGeom_of'» := P2M_LateralTheory_E_ChartsGeom_vpaPf_ChartsGeom_of__cca332f84f34
