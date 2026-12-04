-- Prove2me | Theorems.hex_6c.hex_be.Thm_GlobalTheory_TypeAbove_main
-- name    : GlobalTheory.TypeAbove.main
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:27:40.006994+00:00
-- url     : https://prove2.me/theorems/6cbe2913-d8f7-52d2-8ff3-ac3ac6df5747
-- title:
--   Type Above: main
-- statement:
--   The Type Above construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TypeLocalGlobal.lean#L21-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TypeLocalGlobal.lean#L21-L58

import Mathlib
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_StepJumpDirect
import Definitions.hex_12.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlOfNotIsConjPl
import Definitions.hex_16.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsConjugateSplitPlaceOffStableSet
import Definitions.hex_80.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TypeLocalGlobal
import Theorems.hex_76.hex_ae.Thm_Formalism_BranchingDeterminantCap_OrthogonalSumAlt_main
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass
open Polynomial
open GlobalTheory GlobalTheory.TypeAbove

theorem GlobalTheory.TypeAbove.main : ∀ (D : D7) (P : PairedCharacterCondition.Pend D), PairedCharacterCondition.admDZ P → SumRepresentations.tie0 D → WDAbove D → TypeLGC P := by sorry
