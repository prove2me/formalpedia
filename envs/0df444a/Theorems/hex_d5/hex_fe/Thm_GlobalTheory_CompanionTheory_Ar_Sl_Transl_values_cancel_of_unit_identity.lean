-- Prove2me | Theorems.hex_d5.hex_fe.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Transl_values_cancel_of_unit_identity
-- name    : GlobalTheory.CompanionTheory.Ar.Sl.Transl.values_cancel_of_unit_identity
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:19:32.816781+00:00
-- url     : https://prove2.me/theorems/d5fee17b-758e-5b89-9743-3f39d4dc818b
-- title:
--   Transl: values cancel of unit identity
-- statement:
--   The Transl construction uses the values cancel of unit identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ValuesIdentityPowerRelation.lean#L41-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ValuesIdentityPowerRelation.lean#L41-L51

import Mathlib
import Definitions.hex_fb.hex_73.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SumMulFG
import Definitions.hex_b3.hex_82.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuesIdentityPowerRelation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.Transl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.Transl

theorem GlobalTheory.CompanionTheory.Ar.Sl.Transl.values_cancel_of_unit_identity {C : Type*} [CommRing C] (T2 T' s t D : C) (X Z Y V c K : Cˣ)
    (a : T2 * (X : C) = s * (Y : C)) (b : (Z : C) * s = D * (t * (V : C)))
    (c1 : T' * (c : C) = t * (K : C)) (hU : X * Z = c * K⁻¹ * V * Y) :
    T2 = D * T' := by sorry
