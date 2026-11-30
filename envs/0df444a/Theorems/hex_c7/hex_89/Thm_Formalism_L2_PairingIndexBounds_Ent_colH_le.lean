-- Prove2me | Theorems.hex_c7.hex_89.Thm_Formalism_L2_PairingIndexBounds_Ent_colH_le
-- name    : Formalism.L2.PairingIndexBounds.Ent.colH_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:49:15.661556+00:00
-- url     : https://prove2.me/theorems/c789123a-aa6c-5f3e-8b2d-c8de79989f86
-- title:
--   Ent: col H le
-- statement:
--   The Ent construction uses the col H le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/ColHLe.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/ColHLe.lean#L22-L26

import Definitions.hex_c5.hex_e1.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CardFilterValLt
import Definitions.hex_75.hex_d4.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TransposeWords_FormCoreSK
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_8c.hex_64.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_ColHLe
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
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.L2.G.Pend

theorem Formalism.L2.PairingIndexBounds.Ent.colH_le {n : ℕ} (ν : Fin n → ℕ) (k : ℕ) : colH ν k ≤ n := by sorry
