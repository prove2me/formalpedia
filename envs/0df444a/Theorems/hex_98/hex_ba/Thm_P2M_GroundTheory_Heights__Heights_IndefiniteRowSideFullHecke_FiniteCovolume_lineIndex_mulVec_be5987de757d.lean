-- Prove2me | Theorems.hex_98.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FiniteCovolume_lineIndex_mulVec_be5987de757d
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FiniteCovolume_lineIndex_mulVec_be5987de757d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:43:18.015876+00:00
-- url     : https://prove2.me/theorems/98ba5c90-c24a-4136-bb06-4d51759e197d
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Finite Covolume line Index mul Vec be5987de757d: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Finite Covolume l
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Finite Covolume line Index mul Vec be5987de757d construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Finite Covolume line Index mul Vec be5987de757d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/IsClosedUnitaryOfComplex.lean#L517-L540
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/IsClosedUnitaryOfComplex.lean#L517-L540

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

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FiniteCovolume_lineIndex_mulVec_be5987de757d (V : HermSpace E N) (L : Submodule (𝓞 E) (Fin N → E))
    (g : unitaryGroup V) (hg : g ∈ stab V L) (v : Fin N → E) :
    lineIndex L (((g : GL (Fin N) E) : Matrix (Fin N) (Fin N) E) *ᵥ v) = lineIndex L v := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«FiniteCovolume».«lineIndex_mulVec» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FiniteCovolume_lineIndex_mulVec_be5987de757d
