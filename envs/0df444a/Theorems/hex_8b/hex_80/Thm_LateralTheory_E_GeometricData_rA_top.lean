-- Prove2me | Theorems.hex_8b.hex_80.Thm_LateralTheory_E_GeometricData_rA_top
-- name    : LateralTheory.E.GeometricData.rA_top
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:26:07.364477+00:00
-- url     : https://prove2.me/theorems/8b808e4c-48a1-57bd-9449-c6c09353fadd
-- title:
--   Geometric Data: r A top
-- statement:
--   The Geometric Data construction uses the r A top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/GeometricDataOfLines.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/GeometricDataOfLines.lean#L8-L11

import Definitions.hex_fe.hex_c4.Def_Development_EtaleCohomology_EtaleSheaves_EmbedNonDeg
import Definitions.hex_0c.hex_61.Def_Development_EtaleCohomology_EtaleSheaves_GeometricDataOfLines
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut LateralTheory.E.StandardEtaleChartsIdempotentGluing LateralTheory.E.ChartsGeom_vpaPf
open LateralTheory LateralTheory.E LateralTheory.E.GeometricData

theorem LateralTheory.E.GeometricData.rA_top {A : Type} [CommRing A] {Z : Scheme.{0}} (p : Z ⟶ Spec (CommRingCat.of A)) :
    rA p ⊤ = p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom := by sorry
