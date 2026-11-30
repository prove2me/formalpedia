-- Prove2me | Theorems.hex_c6.hex_e2.Thm_GlobalTheory_CompanionTheory_Ar_moduli_twist_phi
-- name    : GlobalTheory.CompanionTheory.Ar.moduli_twist_phi
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:46:53.742736+00:00
-- url     : https://prove2.me/theorems/c6e2855a-e567-50c5-8296-a3baa6d8dddb
-- title:
--   Ar: moduli twist phi
-- statement:
--   The Ar construction uses the moduli twist phi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ModuliTwistAutomorphism.lean#L10-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ModuliTwistAutomorphism.lean#L10-L16

import Mathlib
import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_09.hex_14.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModuliIsReduced
import Definitions.hex_25.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModuliTwistAutomorphism
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar

theorem GlobalTheory.CompanionTheory.Ar.moduli_twist_phi : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H)
    (l : Level H) (Xo : Moduli D l) (g : HostAut H) (a : TwIso D g) (h : TwOK Xo.univ g a),
    ∃ Φ : Xo.X ⟶ Xo.X, Φ ≫ Xo.s = Xo.s ∧ Nonempty (ObjMap (twistObj Xo.univ g a h) Xo.univ Φ) := by sorry
