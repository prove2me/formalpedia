-- Prove2me | Theorems.hex_b8.hex_3a.Thm_GlobalTheory_ImgSpec_constructible_local
-- name    : GlobalTheory.ImgSpec.constructible_local
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:34:51.601981+00:00
-- url     : https://prove2.me/theorems/b83a12c8-eb24-5bae-89d1-37903cc983db
-- title:
--   Img Spec: constructible local
-- statement:
--   The Img Spec construction uses the constructible local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProperSpecializationLocallyLifts.lean#L12-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProperSpecializationLocallyLifts.lean#L12-L32

import Mathlib
import Definitions.hex_8a.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCochFrame
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_23.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProperSpecializationLocallyLifts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField MonoidalCategory CartesianMonoidalCategory MonObj Matrix Topology
open Formalism.BasicNotions ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj ComplexOrder
open GlobalTheory GlobalTheory.CubeFib GlobalTheory.LieMet GlobalTheory.LieHt GlobalTheory.LocM.Frm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh GlobalTheory.Toroidal GlobalTheory.HeightParts GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.BdFib
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ImgSpec

theorem GlobalTheory.ImgSpec.constructible_local {X : Type*} [TopologicalSpace X] {C : Set X}
    (hC : Topology.IsConstructible C) (x₀ : X) :
    ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧
      ((∀ z ∈ U, x₀ ⤳ z → z ∈ C) ∨ (∀ z ∈ U, x₀ ⤳ z → z ∉ C)) := by sorry
