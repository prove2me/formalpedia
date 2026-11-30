-- Prove2me | Theorems.hex_b7.hex_e1.Thm_Formalism_MainNotions_flipOneThree_Pf_card_fiber_restriction_pi
-- name    : Formalism.MainNotions.flipOneThree.Pf.card_fiber_restriction_pi
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:58:37.236267+00:00
-- url     : https://prove2.me/theorems/b7e13f02-a236-5ff2-a684-83d99571cc45
-- title:
--   Pf: card fiber restriction pi
-- statement:
--   The Pf construction uses the card fiber restriction pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/LocalHypothesisOfGlobal.lean#L10-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/LocalHypothesisOfGlobal.lean#L10-L56

import Definitions.hex_46.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MeanDefs
import Definitions.hex_03.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_SgSegUnique
import Definitions.hex_a9.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LocalHypothesisOfGlobal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree

theorem Formalism.MainNotions.flipOneThree.Pf.card_fiber_restriction_pi {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (φ : ι' → ι)
    (hφ : Function.Injective φ) (S : Finset ℕ) (A' : ι' → ℕ) (hA' : ∀ i, A' i ∈ S) :
    ((Fintype.piFinset (fun _ : ι => S)).filter (fun A => A ∘ φ = A')).card =
      S.card ^ (Fintype.card ι - Fintype.card ι') := by sorry
