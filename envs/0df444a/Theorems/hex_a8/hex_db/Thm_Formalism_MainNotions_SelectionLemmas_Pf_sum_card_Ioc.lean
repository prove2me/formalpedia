-- Prove2me | Theorems.hex_a8.hex_db.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sum_card_Ioc
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.sum_card_Ioc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:59:34.910429+00:00
-- url     : https://prove2.me/theorems/a8db2176-9f07-55c0-ae27-e02ca885fb5f
-- title:
--   Pf: sum card Ioc
-- statement:
--   The Pf construction uses the sum card Ioc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/StrictMonoIntExists.lean#L233-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/StrictMonoIntExists.lean#L233-L244

import Definitions.hex_c5.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NonemptyDvrSettingOfStandard
import Definitions.hex_96.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_StrictMonoIntExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r)
variable {F} {L₁ N₁ : ℕ}

theorem Formalism.MainNotions.SelectionLemmas.Pf.sum_card_Ioc (g : ℕ → ℤ) (hg : Monotone g) (P : ℤ → Prop) [DecidablePred P] (m : ℕ) :
    ∑ j ∈ Finset.range m, ((Finset.Ioc (g j) (g (j + 1))).filter P).card = ((Finset.Ioc (g 0) (g m)).filter P).card := by sorry
