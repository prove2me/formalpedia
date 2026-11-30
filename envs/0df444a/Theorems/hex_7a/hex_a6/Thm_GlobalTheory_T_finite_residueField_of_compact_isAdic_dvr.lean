-- Prove2me | Theorems.hex_7a.hex_a6.Thm_GlobalTheory_T_finite_residueField_of_compact_isAdic_dvr
-- name    : GlobalTheory.T.finite_residueField_of_compact_isAdic_dvr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:40:56.251039+00:00
-- url     : https://prove2.me/theorems/7aa64a14-3f41-480d-9840-b798860e541e
-- title:
--   T: finite residue Field of compact is Adic dvr
-- statement:
--   The T construction uses the finite residue Field of compact is Adic dvr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteResidueFieldOfCompactIsAdicDvrStatement.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteResidueFieldOfCompactIsAdicDvrStatement.lean#L10-L13

import Mathlib
import Definitions.hex_c1.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteResidueFieldOfCompactIsAdicDvr
import Mathlib
import Definitions.hex_a9.hex_69.Def_Formalism_CharacterColumnKernels_StatementRho
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_54.hex_2b.Def_ReciprocityTheory_Hypotheses_GalCohDefs
import Definitions.hex_b0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevRepZApply
import Definitions.hex_5b.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteResidueFieldOfCompactIsAdicDvrStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finite_residueField_of_compact_isAdic_dvr : ∀ {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [TopologicalSpace O]
    [IsTopologicalRing O] [CompactSpace O], IsAdic (IsLocalRing.maximalIdeal O) →
    Finite (IsLocalRing.ResidueField O) := by sorry
