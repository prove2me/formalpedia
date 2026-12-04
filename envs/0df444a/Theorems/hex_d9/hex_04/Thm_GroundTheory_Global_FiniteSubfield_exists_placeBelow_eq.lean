-- Prove2me | Theorems.hex_d9.hex_04.Thm_GroundTheory_Global_FiniteSubfield_exists_placeBelow_eq
-- name    : GroundTheory.Global.FiniteSubfield.exists_placeBelow_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:30:52.969775+00:00
-- url     : https://prove2.me/theorems/d90456e8-58b1-5559-b107-3c1e9ea79f30
-- title:
--   Finite Subfield: exists place Below eq
-- statement:
--   The Finite Subfield construction uses the exists place Below eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/PrimesAbove.lean#L80-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/PrimesAbove.lean#L80-L90

import Mathlib
import Definitions.hex_82.hex_7c.Def_GroundTheory_GlobalFields_GlobalReciprocity_NormSquare
import Definitions.hex_1e.hex_57.Def_GroundTheory_GlobalFields_CyclotomicCharacters_DegreeDecomposition
import Definitions.hex_15.hex_71.Def_GroundTheory_GlobalFields_GlobalReciprocity_PrimesAbove
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IntermediateField
open scoped Pointwise
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.FiniteSubfield
variable (P : Ideal (𝓞 ℚ̄)) [P.IsPrime] (hP : P ≠ ⊥)
variable {P}
variable (P)

theorem GroundTheory.Global.FiniteSubfield.exists_placeBelow_eq (K : FiniteSubfield) (v : HeightOneSpectrum (𝓞 K.1)) :
    ∃ (P : Ideal (𝓞 ℚ̄)) (_ : P.IsPrime) (hP : P ≠ ⊥), placeBelow P hP K = v := by sorry
