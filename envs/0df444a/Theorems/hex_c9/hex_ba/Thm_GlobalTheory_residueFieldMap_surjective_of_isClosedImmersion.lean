-- Prove2me | Theorems.hex_c9.hex_ba.Thm_GlobalTheory_residueFieldMap_surjective_of_isClosedImmersion
-- name    : GlobalTheory.residueFieldMap_surjective_of_isClosedImmersion
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:34:54.020256+00:00
-- url     : https://prove2.me/theorems/c9ba947b-3da0-4313-ab29-afa29ba6e85f
-- title:
--   Global Theory: residue Field Map surjective of is Closed Immersion
-- statement:
--   The Global Theory construction uses the residue Field Map surjective of is Closed Immersion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosedImmersionResidueFieldSurjective.lean#L6-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosedImmersionResidueFieldSurjective.lean#L6-L14

import Mathlib
import Definitions.hex_b0.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedImmersionResidueFieldSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open GlobalTheory

theorem GlobalTheory.residueFieldMap_surjective_of_isClosedImmersion
    (X Y : AlgebraicGeometry.Scheme.{0}) (i : X ⟶ Y) [AlgebraicGeometry.IsClosedImmersion i]
    (x : X) : Function.Surjective (i.residueFieldMap x).hom := by sorry
