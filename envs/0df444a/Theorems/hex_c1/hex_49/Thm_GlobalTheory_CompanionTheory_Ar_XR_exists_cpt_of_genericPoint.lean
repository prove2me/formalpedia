-- Prove2me | Theorems.hex_c1.hex_49.Thm_GlobalTheory_CompanionTheory_Ar_XR_exists_cpt_of_genericPoint
-- name    : GlobalTheory.CompanionTheory.Ar.XR.exists_cpt_of_genericPoint
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:01:33.304645+00:00
-- url     : https://prove2.me/theorems/c1493beb-6a9c-55e6-937b-29d0e8bdf419
-- title:
--   XR: exists cpt of generic Point
-- statement:
--   The XR construction uses the exists cpt of generic Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GenericPointNormalCoords.lean#L72-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GenericPointNormalCoords.lean#L72-L111

import Mathlib
import Definitions.hex_87.hex_52.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrData
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ea.hex_36.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_MemEigSpOfMemHtDual
import Definitions.hex_47.hex_d6.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFullLevelAt
import Definitions.hex_40.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsCptGenResidueFieldGeneric
import Definitions.hex_47.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericPointsInGenericFibreStatement
import Definitions.hex_1d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FieldPointLiftsGenericFibreStatement
import Definitions.hex_a5.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectiveOverCoordsExistStatement
import Definitions.hex_fe.hex_de.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectiveOverRestrictIntStatement
import Definitions.hex_29.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericPointNormalCoords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.XR
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.XR

theorem GlobalTheory.CompanionTheory.Ar.XR.exists_cpt_of_genericPoint : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H), ∀ (l : Geo.Tor.Level H) (Xo : Moduli D l) (c : Coeff l) (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)), ∀ e ∈ genericPoints Y.X, ∃ (K : Type) (_ : Field K) (_ : CharZero K) (n : ℕ) (x : Fin n → K) (y : Sp K ⟶ Xo.XF c), CoordTie ℤ (y ≫ Y.j) x ∧ Flat.NormalCpt (y ≫ Y.j) ∧ GlobalTheory.CompanionTheory.Ar.genPt (y ≫ Y.j) = e := by sorry
