-- Prove2me | Theorems.hex_b3.hex_84.Thm_P2M_LateralTheory_E_ProjectiveLineCharts__rA_comp_756d24fd14c7
-- name    : P2M_LateralTheory_E_ProjectiveLineCharts__rA_comp_756d24fd14c7
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:30:40.511118+00:00
-- url     : https://prove2.me/theorems/b384a8e0-9733-5943-94da-2e45291cfffb
-- title:
--   P2 M Lateral Theory E Projective Line Charts  r A comp 756d24fd14c7: P2 M Lateral Theory E Projective Line Charts  r A comp 756d24fd14c7
-- statement:
--   The P2 M Lateral Theory E Projective Line Charts  r A comp 756d24fd14c7 construction uses the P2 M Lateral Theory E Projective Line Charts  r A comp 756d24fd14c7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ProjectiveLineTwoAffineChartsPolynomialGenerated.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ProjectiveLineTwoAffineChartsPolynomialGenerated.lean#L21-L25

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

theorem P2M_LateralTheory_E_ProjectiveLineCharts__rA_comp_756d24fd14c7 {A : Type} [CommRing A] {Z L : Scheme.{0}} (u : Z ⟶ L) (l : L ⟶ Spec (CommRingCat.of A))
    (W : L.Opens) : rA (u ≫ l) (u ⁻¹ᵁ W) = (u.app W).hom.comp (rA l W) := by sorry

alias «LateralTheory».«E».«ProjectiveLineCharts₂».«rA_comp» := P2M_LateralTheory_E_ProjectiveLineCharts__rA_comp_756d24fd14c7
