-- Prove2me | Theorems.hex_bd.hex_50.Thm_P2M_GlobalTheory_SmGL_Exponents_wordMult_prod__d2e8fbf98ae6
-- name    : P2M_GlobalTheory_SmGL_Exponents_wordMult_prod__d2e8fbf98ae6
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:14:57.926307+00:00
-- url     : https://prove2.me/theorems/bd508e68-06b5-5247-9e44-3689ee9a25b5
-- title:
--   P2 M Global Theory Sm GL Exponents word Mult prod  d2e8fbf98ae6: P2 M Global Theory Sm GL Exponents word Mult prod  d2e8fbf98ae6
-- statement:
--   The P2 M Global Theory Sm GL Exponents word Mult prod  d2e8fbf98ae6 construction uses the P2 M Global Theory Sm GL Exponents word Mult prod  d2e8fbf98ae6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LengthFilterFinRange.lean#L72-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LengthFilterFinRange.lean#L72-L136

import Mathlib
import Definitions.hex_e8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InstAddCommGroupTwo
import Definitions.hex_33.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SecondCountableAndT2LocalField
import Definitions.hex_ba.hex_97.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RadfordShufflePolynomialHolds
import Definitions.hex_49.hex_45.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ExponentSeparation
import Definitions.hex_cd.hex_df.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacquetModuleMapInjectiveOfInjectiveStatement
import Definitions.hex_53.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicProductTwoRepsEquivTwoBlockInductionStatement
import Definitions.hex_71.hex_52.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEquivDetCharacterOfIrreducibleRankLeOneStatement
import Definitions.hex_97.hex_75.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicInductionDetCharactersRankOneEquivStatement
import Definitions.hex_64.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetTensorEquivLeviCharacterStatement
import Definitions.hex_68.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JordanHolderMultiplicityJacquetEqBorelJacquetOfSStatement
import Definitions.hex_94.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CountBindWordShuffleByPositionsStatement
import Definitions.hex_98.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubsingletonBorelJacquetOfCuspidalSegmentJacquetStatement
import Definitions.hex_eb.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JordanHolderMultiplicityNormalizedBorelJacquetUnStatement
import Definitions.hex_cb.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnramifiedExponentOfIwahoriFixedVectorStatement
import Definitions.hex_2d.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnramifiedCharSumsStrictConeVanishEachStatement
import Definitions.hex_7a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ShuffleCountLinearIndependentClassesStatement
import Definitions.hex_53.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacquetWordMultiplicityAdditiveJordanHolderStatement
import Definitions.hex_d1.hex_18.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JordanHolderMultiplicityLeviCharGeometricLemmaCeStatement
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LengthFilterFinRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SmGL.Exponents ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.SmGL GlobalTheory.SmGL.Exponents
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_GlobalTheory_SmGL_Exponents_wordMult_prod__d2e8fbf98ae6 (hG : JacquetOfInducedFiltration k) (hC : CellSemisimplification k) {r t : ℕ}
    {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {π₁ : Representation ℂ (GL (Fin r) k) V} {π₂ : Representation ℂ (GL (Fin t) k) W}
    (s₁ : IsSmooth π₁) (s₂ : IsSmooth π₂) (h₁ : HasFiniteLength π₁) (h₂ : HasFiniteLength π₂)
    (w : Fin (r + t) → ℂˣ) :
    wordMult (prod₂ π₁ π₂) (List.ofFn w) = ∑ ε : Fin (r + t) → Bool,
      wordMult π₁ (((List.finRange (r + t)).filter fun j => !ε j).map w) *
        wordMult π₂ (((List.finRange (r + t)).filter ε).map w) := by sorry

alias «GlobalTheory».«SmGL».«Exponents».«wordMult_prod₂» := P2M_GlobalTheory_SmGL_Exponents_wordMult_prod__d2e8fbf98ae6
