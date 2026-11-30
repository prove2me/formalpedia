-- Prove2me | Theorems.hex_74.hex_e2.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FiniteCovolume_hf_mulVec_d509c46c35b1
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FiniteCovolume_hf_mulVec_d509c46c35b1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:43:23.575367+00:00
-- url     : https://prove2.me/theorems/74e277e2-dcbe-4bf4-9eb5-750c90612c23
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Finite Covolume hf mul Vec d509c46c35b1: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Finite Covolume hf mul Ve
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Finite Covolume hf mul Vec d509c46c35b1 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Finite Covolume hf mul Vec d509c46c35b1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/IsClosedUnitaryOfComplex.lean#L487-L501
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/IsClosedUnitaryOfComplex.lean#L487-L501

import Mathlib
import Definitions.hex_0a.hex_ec.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_StrongApproximation_SAOpenStatement
import Definitions.hex_ef.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_IsClosedUnitaryOfComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.FiniteCovolume
open NumberField Matrix MeasureTheory
open scoped ENNReal ComplexOrder TensorProduct
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FiniteCovolume_hf_mulVec_d509c46c35b1 {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : R →+* R)
    (J g : Matrix ι ι R) (x y : ι → R) :
    ReciprocityTheory.ChartRestriction.G.SA.hf σ J (g *ᵥ x) (g *ᵥ y) =
      ReciprocityTheory.ChartRestriction.G.SA.hf σ (gᵀ * J * g.map σ) x y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«FiniteCovolume».«hf_mulVec» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FiniteCovolume_hf_mulVec_d509c46c35b1
