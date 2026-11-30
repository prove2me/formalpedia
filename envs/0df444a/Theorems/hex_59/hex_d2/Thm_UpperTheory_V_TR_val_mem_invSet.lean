-- Prove2me | Theorems.hex_59.hex_d2.Thm_UpperTheory_V_TR_val_mem_invSet
-- name    : UpperTheory.V.TR.val_mem_invSet
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:11:19.431895+00:00
-- url     : https://prove2.me/theorems/59d24918-4325-5c9f-9d0c-5479f6d3bbf0
-- title:
--   TR: val mem inv Set
-- statement:
--   The TR construction uses the val mem inv Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/RealCusp.lean#L107-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/RealCusp.lean#L107-L107

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Definitions.hex_c1.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RealCusp
import Theorems.hex_22.hex_f0.Thm_GlobalTheory_CuspRep_val_mem_invSet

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
omit [NumberField E] [IsTotallyReal E]

theorem UpperTheory.V.TR.val_mem_invSet (y : GL (Fin a) (Rinf E)) : (toL y.val) ∈ invSet E a := by sorry
