-- Prove2me | Theorems.hex_bc.hex_f9.Thm_GlobalTheory_T_isStrict_face_of_smoothCone_polyhedralFan
-- name    : GlobalTheory.T.isStrict_face_of_smoothCone_polyhedralFan
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T23:03:52.151714+00:00
-- url     : https://prove2.me/theorems/bcf9722d-1855-5f42-abd8-2884ccb1972a
-- title:
--   T: is Strict face of smooth Cone polyhedral Fan
-- statement:
--   The T construction uses the is Strict face of smooth Cone polyhedral Fan property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsStrictFaceOfSmoothConePolyhedralFanStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsStrictFaceOfSmoothConePolyhedralFanStatement.lean#L7-L8

import Mathlib
import Definitions.hex_cb.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsStrictFaceOfSmoothConePolyhedralFan
import Mathlib
import Definitions.hex_b5.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotIsPrimZero
import Definitions.hex_2e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsStrictFaceOfSmoothConePolyhedralFanStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isStrict_face_of_smoothCone_polyhedralFan : ∀ (O : Type) [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] (bar : O → O) (φ : InvFun O) (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X], IsPolyFanOn bar φ X → Dominates bar X → ∀ (m m' : ℕ) (γ : Fin m → LinearMap.BilinForm ℤ X) (s : Fin m' ↪ Fin m), IsCone bar φ γ → IsStrict bar φ fun i => γ (s i) := by sorry
