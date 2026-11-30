-- Prove2me | Theorems.hex_9f.hex_58.Thm_Formalism_MainNotions_N_Ln34_u2ringPfE_mem_max
-- name    : Formalism.MainNotions.N.Ln34.u2ringPfE_mem_max
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:36:03.294279+00:00
-- url     : https://prove2.me/theorems/9f5805a0-29de-51ed-bd60-a63c91eb1406
-- title:
--   Ln34: u2ring Pf E mem max
-- statement:
--   The Ln34 construction uses the u2ring Pf E mem max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/U2ringPfEMkAeval.lean#L17-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/U2ringPfEMkAeval.lean#L17-L26

import Mathlib
import Definitions.hex_10.hex_3d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_U2ringPfDMain
import Definitions.hex_58.hex_df.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_U2ringPfEMkAeval
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
local notation "mkI" y => Ideal.Quotient.mk (DualFramesAlt.eigenRingInvariants.Ia y)

theorem Formalism.MainNotions.N.Ln34.u2ringPfE_mem_max (p : ℕ) [hp : Fact p.Prime] (hpm : (p : O) ∈ IsLocalRing.maximalIdeal O)
    {x : O} (hroot : (1 + x) ^ p = 1) : x ∈ IsLocalRing.maximalIdeal O := by sorry
