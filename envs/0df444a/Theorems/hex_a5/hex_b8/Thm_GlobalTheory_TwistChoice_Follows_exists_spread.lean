-- Prove2me | Theorems.hex_a5.hex_b8.Thm_GlobalTheory_TwistChoice_Follows_exists_spread
-- name    : GlobalTheory.TwistChoice.Follows.exists_spread
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:42:43.344661+00:00
-- url     : https://prove2.me/theorems/a5b804ae-c91d-560f-be72-4bd26ff1723e
-- title:
--   Follows: exists spread
-- statement:
--   The Follows construction uses the exists spread property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTiedChoiceOfReads.lean#L734-L754
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTiedChoiceOfReads.lean#L734-L754

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_9f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeSame
import Definitions.hex_aa.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiedChoiceOfReads
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistChoice
variable {D : D7}
variable {D₀ D₁ : D7} {E₀ : IntegralHeckeForms.XD D₀} {E₁ : IntegralHeckeForms.XD D₁} {E : IntegralHeckeForms.XD D}

theorem GlobalTheory.TwistChoice.Follows.exists_spread (h : Follows D₀ E₀ D E) (hG : IsGalois ℚ ↥D.LL0) (hc : TwCoverPair D) {A : Finset ℕ}
    {U : Finset (TwPack D₀)} (hU : Shaped A U) :
    ∃ (t : TwPl D → TwPack D) (sd : D.what₂.places.Pl → Bool), (∀ w, ∃ p ∈ U, HEq p (t w)) ∧ SidesOk t sd := by sorry
