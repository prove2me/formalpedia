-- Prove2me | Theorems.hex_d2.hex_ad.Thm_Formalism_MainNotions_TestSideCounting_tr_bA_emb
-- name    : Formalism.MainNotions.TestSideCounting.tr_bA_emb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:24:37.205072+00:00
-- url     : https://prove2.me/theorems/d2adace6-3367-51f3-b77f-1db5dc434497
-- title:
--   Test Side Counting: tr b A emb
-- statement:
--   The Test Side Counting construction uses the tr b A emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/OneSidedLemma4.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/OneSidedLemma4.lean#L14-L16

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

theorem Formalism.MainNotions.TestSideCounting.tr_bA_emb (K : Type) [CommRing K] {k n : ℕ} (g : S → Matrix (Fin k) (Fin k) K) (s : S)
    (F : MvPolynomial (Fin k × Fin n) K) : blockAct K g (blockEmb K s F) = blockEmb K s (rowAct K (g s) F) := by sorry
