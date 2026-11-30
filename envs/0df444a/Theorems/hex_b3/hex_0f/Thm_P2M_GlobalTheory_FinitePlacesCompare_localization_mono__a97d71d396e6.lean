-- Prove2me | Theorems.hex_b3.hex_0f.Thm_P2M_GlobalTheory_FinitePlacesCompare_localization_mono__a97d71d396e6
-- name    : P2M_GlobalTheory_FinitePlacesCompare_localization_mono__a97d71d396e6
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:12:04.573008+00:00
-- url     : https://prove2.me/theorems/b30fc7cc-8ae4-5cd0-9500-b9581e60c59f
-- title:
--   P2 M Global Theory Finite Places Compare localization mono  a97d71d396e6: P2 M Global Theory Finite Places Compare localization mono  a97d71d396e6
-- statement:
--   The P2 M Global Theory Finite Places Compare localization mono  a97d71d396e6 construction uses the P2 M Global Theory Finite Places Compare localization mono  a97d71d396e6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FpTiedIffExistsLeafFP.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FpTiedIffExistsLeafFP.lean#L20-L23

import Mathlib
import Definitions.hex_41.hex_e5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_FunctionalLowerBoundOfConditionsNumeric
import Definitions.hex_7e.hex_c1.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ScaledValuationFormula
import Definitions.hex_16.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FpTiedIffExistsLeafFP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.FinitePlacesCompare
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.Indef.Tree GlobalTheory.IndefiniteRowSideFullHecke.ScaledValuationFormula
variable {K : Type} [Field K] [NumberField K]
omit [NumberField K]

theorem P2M_GlobalTheory_FinitePlacesCompare_localization_mono__a97d71d396e6 {W : Type} [AddCommGroup W] [Module (𝓞 K) W] (p : Ideal (𝓞 K)) [p.IsPrime]
    {L L' : Submodule (𝓞 K) W} (h : L ≤ L') : Formalism.HermitianLatticesTheory.localization₂ p L ≤ Formalism.HermitianLatticesTheory.localization₂ p L' := by sorry

alias «GlobalTheory».«FinitePlacesCompare».«localization_mono'» := P2M_GlobalTheory_FinitePlacesCompare_localization_mono__a97d71d396e6
