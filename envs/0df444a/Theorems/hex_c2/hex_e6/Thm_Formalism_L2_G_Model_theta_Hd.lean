-- Prove2me | Theorems.hex_c2.hex_e6.Thm_Formalism_L2_G_Model_theta_Hd
-- name    : Formalism.L2.G.Model.theta_Hd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T09:28:48.677876+00:00
-- url     : https://prove2.me/theorems/c2e60e8f-e357-42f6-982d-b7cf61c8582e
-- title:
--   Model: theta Hd
-- statement:
--   The Model construction uses the theta Hd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/LetterB.lean#L345-L361
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/LetterB.lean#L345-L361

import Definitions.hex_73.hex_90.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_Letter
import Definitions.hex_95.hex_e4.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_LetterB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems

theorem Formalism.L2.G.Model.theta_Hd (R : Type) [CommRing R] [IsDomain R] (m : ℕ) (hm : 1 ≤ m) (d : ℕ) (vec : Bool) :
    (Hd R (m + 1) d).map (theta R m vec).toLinearMap = dualWeyl R (m + 1) (m + 1) (nuL m d vec) := by sorry
