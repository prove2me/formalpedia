-- Prove2me | Theorems.hex_d9.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_BilQ_coeff_xz_rename
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.BilQ.coeff_xz_rename
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:36:41.296137+00:00
-- url     : https://prove2.me/theorems/d9e48f59-f892-5a3a-a1aa-91057cf6e581
-- title:
--   Bil Q: coeff xz rename
-- statement:
--   The Bil Q construction uses the coeff xz rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SubstitutionBilinearFormTransform.lean#L38-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SubstitutionBilinearFormTransform.lean#L38-L105

import Mathlib
import Definitions.hex_42.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SqMap
import Definitions.hex_c8.hex_ad.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_HStable
import Definitions.hex_28.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SubstitutionBilinearFormTransform
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.FrGauge GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.BilQ
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl Formalism.L2.Pj GlobalTheory.CompanionTheory.Ar.Flat.FrGauge
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {R : Type} [CommRing R] {d d' : ℕ}
local notation "eX" => ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.eXv
local notation "eZ'" => ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.eZ

theorem GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.BilQ.coeff_xz_rename (P Q : PS R 1 d) (a b : Fin d) :
    MvPowerSeries.coeff (Finsupp.single ((0 : Fin 2), a) 1 + Finsupp.single ((1 : Fin 2), b) 1)
        (MvPowerSeries.rename (eX d) P * MvPowerSeries.rename (eZ' d) Q) =
      MvPowerSeries.coeff (Finsupp.single ((0 : Fin 1), a) 1) P *
        MvPowerSeries.coeff (Finsupp.single ((0 : Fin 1), b) 1) Q := by sorry
