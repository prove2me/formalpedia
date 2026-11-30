-- Prove2me | Theorems.hex_cb.hex_2e.Thm_Formalism_L2_G_Model_rowAct_inv_left
-- name    : Formalism.L2.G.Model.rowAct_inv_left
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:46:39.113053+00:00
-- url     : https://prove2.me/theorems/cb2e1a89-ff47-5bd0-a3fb-421aaea6edda
-- title:
--   Model: row Act inv left
-- statement:
--   The Model construction uses the row Act inv left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/Cartan.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/Cartan.lean#L23-L27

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

theorem Formalism.L2.G.Model.rowAct_inv_left (K : Type) [Field K] (k n : ℕ) (g : Matrix (Fin k) (Fin k) K) (hg : IsUnit g.det)
    (P : MvPolynomial (Fin k × Fin n) K) : rowAct K g⁻¹ (rowAct K g P) = P := by sorry
