-- Prove2me | Theorems.hex_4a.hex_28.Thm_Formalism_MainNotions_TestSideCounting_tr_multi_twist
-- name    : Formalism.MainNotions.TestSideCounting.tr_multi_twist
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:53:57.203157+00:00
-- url     : https://prove2.me/theorems/4a28622e-a09a-5f37-b2c6-6d50f5a99562
-- title:
--   Test Side Counting: tr multi twist
-- statement:
--   The Test Side Counting construction uses the tr multi twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/OneSidedLemma4.lean#L46-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/OneSidedLemma4.lean#L46-L64

import Definitions.hex_df.hex_53.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_DvdOfCompl
import Definitions.hex_20.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_OneSidedLemma4
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
open Formalism.L2.G.Model
variable {S : Type} [Fintype S] [DecidableEq S]

theorem Formalism.MainNotions.TestSideCounting.tr_multi_twist (K : Type) [Field K] (m : ℕ) (hm : 1 ≤ m) (vec : S → Bool) (d : S → ℕ)
    (M : S → Matrix (Fin (m + 1)) (Fin (m + 1)) K) (hM : ∀ s, IsUnit (M s).det)
    (G : MvPolynomial (S × Fin (m + 1)) K) (hG : G ∈ Pol K (m + 1) d) :
    (∏ s, (M s).det ^ (letterWt m (d s) (vec s) (Fin.last m))) • blockAct K M (Th0 K m vec G) =
      Th0 K m vec (Lin (fun s => Aa (vec s) (M s)) G) := by sorry
