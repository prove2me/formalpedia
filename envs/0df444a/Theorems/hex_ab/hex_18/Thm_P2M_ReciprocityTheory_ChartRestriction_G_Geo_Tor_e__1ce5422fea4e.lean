-- Prove2me | Theorems.hex_ab.hex_18.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_e__1ce5422fea4e
-- name    : P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_e__1ce5422fea4e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:28:08.571319+00:00
-- url     : https://prove2.me/theorems/ab18b997-4b9b-49aa-8fa6-5c3f41565696
-- title:
--   P2 M Reciprocity Theory Chart Restriction G Geo Tor e  1ce5422fea4e: P2 M Reciprocity Theory Chart Restriction G Geo Tor e  1ce5422fea4e
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction G Geo Tor e  1ce5422fea4e construction uses the P2 M Reciprocity Theory Chart Restriction G Geo Tor e  1ce5422fea4e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/VtPull.lean#L197-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/VtPull.lean#L197-L203

import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_ef.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtPull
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
variable {S : Scheme.{0}} {A : Over S} [GrpObj A]
variable {L : LB A.left} {k : ℤ}

theorem P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_e__1ce5422fea4e {T T' : Over S} (σ : T' ⟶ T) (x : T ⟶ A) :
    ∀ kk, (![(snd T' A).left, (translPt A (σ ≫ x)).left] : Fin 2 → _) kk =
      (σ ▷ A).left ≫ (![(snd T A).left, (translPt A x).left] : Fin 2 → _) kk := by sorry

alias «ReciprocityTheory».«ChartRestriction».«G».«Geo».«Tor».«eθ» := P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_e__1ce5422fea4e
