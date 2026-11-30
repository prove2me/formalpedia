-- Prove2me | Theorems.hex_7c.hex_e9.Thm_GlobalTheory_InvIdem_ci_apply
-- name    : GlobalTheory.InvIdem.ci_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:47:54.111713+00:00
-- url     : https://prove2.me/theorems/7ce98723-1007-5745-9eed-bf85c7017f09
-- title:
--   Inv Idem: ci apply
-- statement:
--   The Inv Idem construction uses the ci apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousAtInvS.lean#L42-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousAtInvS.lean#L42-L42

import Mathlib
import Definitions.hex_a3.hex_60.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneMemH0WeightZero
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_cd.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtInvS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.QSA GlobalTheory.Published
open Matrix
open scoped Quaternion Topology TensorProduct
noncomputable section
open scoped RestrictedProduct
open GlobalTheory GlobalTheory.InvIdem
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.InvIdem.ci_apply (w : InfinitePlace F) (a : AF F) : ci w a = a.1 w := by sorry
