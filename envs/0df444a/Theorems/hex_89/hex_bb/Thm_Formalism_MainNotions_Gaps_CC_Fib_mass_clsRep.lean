-- Prove2me | Theorems.hex_89.hex_bb.Thm_Formalism_MainNotions_Gaps_CC_Fib_mass_clsRep
-- name    : Formalism.MainNotions.Gaps.CC.Fib.mass_clsRep
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:50:41.42919+00:00
-- url     : https://prove2.me/theorems/89bb3166-0c93-5b62-bd04-8ac469087b9c
-- title:
--   Fib: mass cls Rep
-- statement:
--   The Fib construction uses the mass cls Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ClassCountFib.lean#L307-L325
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ClassCountFib.lean#L307-L325

import Definitions.hex_f8.hex_a3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountStmt
import Definitions.hex_eb.hex_f5.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountFib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.CC Formalism.MainNotions.Gaps.CC.Fib
open MulAction
variable {G : Type*} [Group G]

theorem Formalism.MainNotions.Gaps.CC.Fib.mass_clsRep {Γ K U : Subgroup G} (hUK : U ≤ K) (rep : DoubleCoset.Quotient (Γ : Set G) K → G)
    (hrep : ∀ c, DoubleCoset.mk Γ K (rep c) = c) [Fintype (DoubleCoset.Quotient (Γ : Set G) K)]
    [Fintype (DoubleCoset.Quotient (Γ : Set G) U)]
    [Finite (K ⧸ U.subgroupOf K)] (hfin : ∀ c, Finite (Gam Γ K (rep c))) :
    ∑ q : DoubleCoset.Quotient (Γ : Set G) U, ((Nat.card (Gam Γ U (Quotient.out q)) : ℝ))⁻¹ =
      (∑ c, ((Nat.card (Gam Γ K (rep c)) : ℝ))⁻¹) * Nat.card (K ⧸ U.subgroupOf K) := by sorry
