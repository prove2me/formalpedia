-- Prove2me | Theorems.hex_b8.hex_dd.Thm_LateralTheory_E_ChartsGeom_vpaPf_chartMap_comp
-- name    : LateralTheory.E.ChartsGeom_vpaPf.chartMap_comp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:06:48.005286+00:00
-- url     : https://prove2.me/theorems/b8ddaf77-ac8b-53c7-909a-d5a4a32a49c6
-- title:
--   Charts Geom vpa Pf: chart Map comp
-- statement:
--   The Charts Geom vpa Pf construction uses the chart Map comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChartsGeomVpaPf.lean#L43-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChartsGeomVpaPf.lean#L43-L59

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

theorem LateralTheory.E.ChartsGeom_vpaPf.chartMap_comp {Z : Scheme.{0}} (p : Z ⟶ Spec (CommRingCat.of A)) {U : Z.Opens} (hU : IsAffineOpen U)
    (φ : Γ(Z, U) →+* K) (hi : Function.Injective φ) (B : Subalgebra A K) (hr : φ.range = B.toSubring)
    (hA : ∀ a : A, φ (p.appLE ⊤ U le_top ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)) = algebraMap A K a) :
    chartMap hU φ hi B hr ≫ p = Spec.map (CommRingCat.ofHom (algebraMap A B)) := by sorry
