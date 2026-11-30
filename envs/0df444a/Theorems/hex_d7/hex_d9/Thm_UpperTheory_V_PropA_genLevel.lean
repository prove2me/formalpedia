-- Prove2me | Theorems.hex_d7.hex_d9.Thm_UpperTheory_V_PropA_genLevel
-- name    : UpperTheory.V.PropA.genLevel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:51:46.637505+00:00
-- url     : https://prove2.me/theorems/d7d90faa-2105-5116-9c51-fc3202f09f82
-- title:
--   Prop A: gen Level
-- statement:
--   The Prop A construction uses the gen Level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AdditiveValuationNorms/GenLevel.lean#L11-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AdditiveValuationNorms/GenLevel.lean#L11-L31

import Mathlib
import Definitions.hex_03.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_CokLenLeOfRangeLe
import Definitions.hex_b3.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_ABoundOfDescends
import Definitions.hex_cb.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ExistsGen
import Definitions.hex_dd.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_CycRange
import Definitions.hex_89.hex_7f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_PrincGen
import Definitions.hex_f5.hex_ef.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_CycMemPrincIff
import Definitions.hex_a1.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_GenLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V UpperTheory.V.PropA NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Tower

theorem UpperTheory.V.PropA.genLevel :
    ∀ (l : ℕ) [Fact l.Prime] (L₀ : Type) [Field L₀] [NumberField L₀], HasMuQ l L₀ →
      ∃ γ : G L₀ (AlgebraicClosure L₀), IsGen l ⊤ γ ∧ IsLevel l (cycZ L₀ _ l γ : ℤ_[l]) (cZero l L₀) ∧
        ∃ ζ : L₀, IsPrimitiveRoot ζ (l ^ cZero l L₀) := by sorry
