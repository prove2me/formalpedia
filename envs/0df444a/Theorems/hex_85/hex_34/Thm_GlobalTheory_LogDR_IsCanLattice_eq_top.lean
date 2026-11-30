-- Prove2me | Theorems.hex_85.hex_34.Thm_GlobalTheory_LogDR_IsCanLattice_eq_top
-- name    : GlobalTheory.LogDR.IsCanLattice.eq_top
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:50:56.585138+00:00
-- url     : https://prove2.me/theorems/853494fe-4a20-56b7-92cf-75057691bc85
-- title:
--   Is Can Lattice: eq top
-- statement:
--   The Is Can Lattice construction uses the eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ToroidalCompactification.lean#L221-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ToroidalCompactification.lean#L221-L233

import Mathlib
import Definitions.hex_7d.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DenseInterior_23def473f6482931
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_25.hex_47.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactification_bcf75bfa1b1cbe2d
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.LogKS
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LogDR
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X : Scheme.{0}}
attribute [instance] Chart.ring Chart.alg Chart.grp
variable {t : SAB H X} {V : X.Opens}

theorem GlobalTheory.LogDR.IsCanLattice.eq_top {K : Type} [CommRing K] {s : X ⟶ Sp K} {c : Chart t V}
    {L : Submodule Γ(X, c.U.1) (HdR c.A)} (h : IsCanLattice s c L)
    (hs : Function.Surjective (algebraMap Γ(X, c.U.1) c.S)) : L = ⊤ := by sorry
