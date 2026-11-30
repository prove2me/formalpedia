-- Prove2me | Theorems.hex_ce.hex_0f.Thm_P2M_GlobalTheory_EtaleGeomDescent_eq_of_geometric_points__dabfb01aabea
-- name    : P2M_GlobalTheory_EtaleGeomDescent_eq_of_geometric_points__dabfb01aabea
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:30:06.198407+00:00
-- url     : https://prove2.me/theorems/ce0f0b22-6f27-5f6c-b1bd-5dd4146a314d
-- title:
--   P2 M Global Theory Etale Geom Descent eq of geometric points  dabfb01aabea: P2 M Global Theory Etale Geom Descent eq of geometric points  dabfb01aabea
-- statement:
--   The P2 M Global Theory Etale Geom Descent eq of geometric points  dabfb01aabea construction uses the P2 M Global Theory Etale Geom Descent eq of geometric points  dabfb01aabea property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleFaithfullyFlatDescentGeometricPoints.lean#L12-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleFaithfullyFlatDescentGeometricPoints.lean#L12-L21

import Mathlib
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_2e.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleFaithfullyFlatDescentGeometricPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EtaleGeomDescent
open scoped TensorProduct

theorem P2M_GlobalTheory_EtaleGeomDescent_eq_of_geometric_points__dabfb01aabea {R : Type} [CommRing R] [_root_.IsReduced R] (a b : R)
    (h : ∀ (k : Type) [Field k] [IsAlgClosed k] (χ : R →+* k), χ a = χ b) : a = b := by sorry

alias «GlobalTheory».«EtaleGeomDescent».«eq_of_geometric_points'» := P2M_GlobalTheory_EtaleGeomDescent_eq_of_geometric_points__dabfb01aabea
