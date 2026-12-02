-- Prove2me | Theorems.hex_55.hex_15.Thm_UpperTheory_V_PropA_aBound_of_descends
-- name    : UpperTheory.V.PropA.aBound_of_descends
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:39:34.162115+00:00
-- url     : https://prove2.me/theorems/5515ea7c-0e58-5aec-8baf-58999f44a763
-- title:
--   Prop A: a Bound of descends
-- statement:
--   The Prop A construction uses the a Bound of descends property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AdditiveValuationNorms/ABoundOfDescends.lean#L36-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AdditiveValuationNorms/ABoundOfDescends.lean#L36-L55

import Definitions.hex_69.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_ExistsCentresLevel
import Definitions.hex_e7.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_XUnip
import Definitions.hex_4a.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_ShaLeV
import Definitions.hex_bc.hex_bd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_XTwApplyApply
import Definitions.hex_46.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_SecondBound
import Definitions.hex_8e.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_ShaLenEqShaInv
import Definitions.hex_b3.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_ABoundOfDescends
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Tower
open UpperTheory UpperTheory.V UpperTheory.V.PropA
variable (l : ℕ) [Fact l.Prime] (L₀ : Type) [Field L₀] [NumberField L₀]
variable {l L₀}

theorem UpperTheory.V.PropA.aBound_of_descends (hP : GlobalTheory.Published.PoitouTateDuality) (hF : LocalFinitenessK) (hT : LocalTateDualityK) {R c : ℕ}
    (ht : IsTower l L₀ R) {γ : G L₀ (AlgebraicClosure L₀)} (hu : IsLevel l (cycZ L₀ _ l γ : ℤ_[l]) c)
    (hc : ∃ ζ : L₀, IsPrimitiveRoot ζ (l ^ c)) (h : Descends l L₀ γ) : Win.ABound l R L₀ := by sorry
