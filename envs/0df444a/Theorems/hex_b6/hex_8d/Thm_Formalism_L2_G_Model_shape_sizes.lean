-- Prove2me | Theorems.hex_b6.hex_8d.Thm_Formalism_L2_G_Model_shape_sizes
-- name    : Formalism.L2.G.Model.shape_sizes
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T05:29:33.374706+00:00
-- url     : https://prove2.me/theorems/b68d5216-cac8-54b2-842e-26d93768c415
-- title:
--   Model: shape sizes
-- statement:
--   The Model construction uses the shape sizes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/LetterB.lean#L278-L343
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/LetterB.lean#L278-L343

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

theorem Formalism.L2.G.Model.shape_sizes (m : ℕ) (hm : 1 ≤ m) (d : ℕ) (vec : Bool) {K : ℕ} (sz : Fin K → ℕ)
    (hshape : shapeDeg (n := m + 1) sz = nuL m d vec) :
    (∀ k, sz k = 0 ∨ sz k = s0 m vec) ∧ ∑ k, (if sz k = 0 then 0 else 1) = d := by sorry
