-- Prove2me | Theorems.hex_56.hex_9f.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_foldY_perm
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.foldY_perm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:27:59.486157+00:00
-- url     : https://prove2.me/theorems/569f32e0-d6de-4d25-b740-4ca61756dcb9
-- title:
--   Pf: fold Y perm
-- statement:
--   The Pf construction uses the fold Y perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/StabilizerCount.lean#L222-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/StabilizerCount.lean#L222-L230

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_0c.hex_19.Def_Formalism_ThetaLogCoordinates_ProductIdealMonotone_ProductIdealProofs_ElementarySymmetricExpBound
import Definitions.hex_73.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_StabilizerCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0 Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.foldY_perm (G : GAtP p) (m : ℕ) {l l' : List (Fin G.P.nV)} (h : l.Perm l') (x : G.Fn) :
    foldY G m l x = foldY G m l' x := by sorry
