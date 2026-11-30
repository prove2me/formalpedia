-- Prove2me | Theorems.hex_98.hex_fc.Thm_LateralTheory_E_ChartsGeom_vpaPf_coverOfData_of
-- name    : LateralTheory.E.ChartsGeom_vpaPf.coverOfData_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:06:48.817881+00:00
-- url     : https://prove2.me/theorems/98fca436-224d-5024-9355-e5cec52c0b0d
-- title:
--   Charts Geom vpa Pf: cover Of Data of
-- statement:
--   The Charts Geom vpa Pf construction uses the cover Of Data of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChartsGeomVpaPf.lean#L92-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChartsGeomVpaPf.lean#L92-L98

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

theorem LateralTheory.E.ChartsGeom_vpaPf.coverOfData_of (hO : Overlap) : CoverOfData := by sorry
