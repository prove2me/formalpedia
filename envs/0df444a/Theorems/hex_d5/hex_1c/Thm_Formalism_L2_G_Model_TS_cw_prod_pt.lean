-- Prove2me | Theorems.hex_d5.hex_1c.Thm_Formalism_L2_G_Model_TS_cw_prod_pt
-- name    : Formalism.L2.G.Model.TS.cw_prod_pt
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T07:55:14.07245+00:00
-- url     : https://prove2.me/theorems/d51c48a8-ceac-4aba-85db-a56fd4139d17
-- title:
--   TS: cw prod pt
-- statement:
--   The TS construction uses the cw prod pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/TransposeWords/TransposeWordsProofs/CwlApplyWordAppendSingle.lean#L372-L389
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/TransposeWords/TransposeWordsProofs/CwlApplyWordAppendSingle.lean#L372-L389

import Definitions.hex_6c.hex_60.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TransposeWords_FockPairingHighestWeight
import Definitions.hex_22.hex_00.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_ColSums
import Definitions.hex_fa.hex_33.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TransposeWords_TransposeWordsProofs_CwlApplyWordAppendSingle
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
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model Formalism.L2.G.Model.TS
open Formalism.GradedWeylDivisibility
variable {R : Type*} [CommRing R] {r n : ℕ}
open Classical

theorem Formalism.L2.G.Model.TS.cw_prod_pt (m : Fin r × Fin n →₀ ℕ) :
    (∏ v, (cwPt (R := R) v) ^ m v) = if LowerTri m then monomial (cwStrict m) 1 else 0 := by sorry
