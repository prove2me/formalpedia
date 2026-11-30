-- Prove2me | Theorems.hex_d6.hex_b3.Thm_Formalism_L2_G_Model_toNat_antitone
-- name    : Formalism.L2.G.Model.toNat_antitone
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T08:50:37.009943+00:00
-- url     : https://prove2.me/theorems/d6b3ef15-7f26-5d7c-a360-d7cabb19796e
-- title:
--   Model: to Nat antitone
-- statement:
--   The Model construction uses the to Nat antitone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/Cartan.lean#L256-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/Cartan.lean#L256-L261

import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_7a.hex_34.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_MulMemRiemannRochSpaceAdd
import Definitions.hex_78.hex_ff.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_Cartan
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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility

theorem Formalism.L2.G.Model.toNat_antitone {m : ℕ} (lam : Fin (m + 1) → ℤ) (h : Antitone lam) :
    Antitone fun t => (lam t - lam (Fin.last m)).toNat := by sorry
