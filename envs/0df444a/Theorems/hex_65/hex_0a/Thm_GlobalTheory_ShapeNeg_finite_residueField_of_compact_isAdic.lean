-- Prove2me | Theorems.hex_65.hex_0a.Thm_GlobalTheory_ShapeNeg_finite_residueField_of_compact_isAdic
-- name    : GlobalTheory.ShapeNeg.finite_residueField_of_compact_isAdic
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:03:24.886411+00:00
-- url     : https://prove2.me/theorems/650afc53-292d-459c-9551-0d46af2bd7c3
-- title:
--   Shape Neg: finite residue Field of compact is Adic
-- statement:
--   The Shape Neg construction uses the finite residue Field of compact is Adic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteResidueFieldOfCompactIsAdicDvr.lean#L10-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteResidueFieldOfCompactIsAdicDvr.lean#L10-L20

import Mathlib
import Definitions.hex_a9.hex_69.Def_Formalism_CharacterColumnKernels_StatementRho
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_54.hex_2b.Def_ReciprocityTheory_Hypotheses_GalCohDefs
import Definitions.hex_b0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevRepZApply
import Definitions.hex_c1.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteResidueFieldOfCompactIsAdicDvr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.ShapeNeg

theorem GlobalTheory.ShapeNeg.finite_residueField_of_compact_isAdic :
    ∀ {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [TopologicalSpace O]
    [IsTopologicalRing O] [CompactSpace O], IsAdic (IsLocalRing.maximalIdeal O) →
    Finite (IsLocalRing.ResidueField O) := by sorry
