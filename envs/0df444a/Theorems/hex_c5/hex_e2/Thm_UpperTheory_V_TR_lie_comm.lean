-- Prove2me | Theorems.hex_c5.hex_e2.Thm_UpperTheory_V_TR_lie_comm
-- name    : UpperTheory.V.TR.lie_comm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:26:06.516851+00:00
-- url     : https://prove2.me/theorems/c5e23176-5fe3-59f1-8577-961e3efb78db
-- title:
--   TR: lie comm
-- statement:
--   The TR construction uses the lie comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/RealCusp.lean#L248-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/RealCusp.lean#L248-L266

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Definitions.hex_c1.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RealCusp
import Theorems.hex_4f.hex_9f.Thm_GlobalTheory_CuspRep_lie_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR GlobalTheory.CuspRep Formalism.L2.Host
open scoped ContDiff
open UpperTheory UpperTheory.V UpperTheory.V.TR
variable (E : Type) [Field E] [NumberField E]
variable [IsTotallyReal E]
variable {E} {a : ℕ}

theorem UpperTheory.V.TR.lie_comm (X Y : Lie E a) :
    lie E a X * lie E a Y - lie E a Y * lie E a X =
      lie E a (toL (Matrix.of X * Matrix.of Y)) - lie E a (toL (Matrix.of Y * Matrix.of X)) := by sorry
