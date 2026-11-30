-- Prove2me | Theorems.hex_6e.hex_17.Thm_LateralTheory_E_ChartsGeom_vpaPf_chartEquiv_apply
-- name    : LateralTheory.E.ChartsGeom_vpaPf.chartEquiv_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:07:01.520215+00:00
-- url     : https://prove2.me/theorems/6e17f2a4-9b4b-5049-b4b3-1d377dee109b
-- title:
--   Charts Geom vpa Pf: chart Equiv apply
-- statement:
--   The Charts Geom vpa Pf construction uses the chart Equiv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChartsGeomVpaPf.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChartsGeomVpaPf.lean#L15-L16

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

theorem LateralTheory.E.ChartsGeom_vpaPf.chartEquiv_apply {Z : Scheme.{0}} {U : Z.Opens} (φ : Γ(Z, U) →+* K) (hi : Function.Injective φ)
    (B : Subalgebra A K) (hr : φ.range = B.toSubring) (s : Γ(Z, U)) : ((chartEquiv φ hi B hr s : B) : K) = φ s := by sorry
