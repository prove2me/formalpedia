-- Prove2me | Theorems.hex_6d.hex_6b.Thm_GlobalTheory_CurveRootGeometry_FrobFin_isIntegralHom_frob
-- name    : GlobalTheory.CurveRootGeometry.FrobFin.isIntegralHom_frob
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:50:05.429732+00:00
-- url     : https://prove2.me/theorems/6d6b2036-7510-5dbc-abe2-817c2f9212b1
-- title:
--   Frob Fin: is Integral Hom frob
-- statement:
--   The Frob Fin construction uses the is Integral Hom frob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusFiniteIdentityPoints.lean#L10-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusFiniteIdentityPoints.lean#L10-L18

import Mathlib
import Definitions.hex_a4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntEmbCoe
import Definitions.hex_8d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusFiniteIdentityPoints
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CurveRootGeometry GlobalTheory.CurveRootGeometry.FrobFin

theorem GlobalTheory.CurveRootGeometry.FrobFin.isIntegralHom_frob (q : ℕ) [Fact q.Prime] (C : Scheme.{0}) (h : (q : Γ(C, ⊤)) = 0) :
    IsIntegralHom (frob C q h) := by sorry
