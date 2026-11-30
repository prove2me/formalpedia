-- Prove2me | Theorems.hex_6b.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_Flat_nonempty_cptOver_of_flat_preimmersion
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.nonempty_cptOver_of_flat_preimmersion
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:07:00.473796+00:00
-- url     : https://prove2.me/theorems/6b994233-8023-4008-b630-6c28699cc18b
-- title:
--   Flat: nonempty cpt Over of flat preimmersion
-- statement:
--   The Flat construction uses the nonempty cpt Over of flat preimmersion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/NonemptyCptOverOfFlatPreimmersion.lean#L41-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/NonemptyCptOverOfFlatPreimmersion.lean#L41-L65

import Mathlib
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_40.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsCptGenResidueFieldGeneric
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_f8.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueAct
import Definitions.hex_9a.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NonemptyCptOverOfFlatPreimmersion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l}

theorem GlobalTheory.CompanionTheory.Ar.Flat.nonempty_cptOver_of_flat_preimmersion {O : Type} [CommRing O] {β : O →+* c.F} [IsPreimmersion (spMap β)]
    [Flat (spMap β)] (Y : Model Xo c β) (U : Set (Xo.XF c)) (hU : U ∈ irreducibleComponents (Xo.XF c)) :
    Nonempty (CptOver Y U) := by sorry
