-- Prove2me | Theorems.hex_62.hex_64.Thm_GlobalTheory_HeightCounting_CGTrueT_ralg
-- name    : GlobalTheory.HeightCounting.CGTrueT.ralg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-19T10:01:35.746262+00:00
-- url     : https://prove2.me/theorems/62640bad-f7b8-5152-ab11-d53369eebe2b
-- title:
--   CGTrue T: ralg
-- statement:
--   The CGTrue T construction uses the ralg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsRecordCgTrueT.lean#L186-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsRecordCgTrueT.lean#L186-L188

import Mathlib
import Definitions.hex_d9.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CGTrueT
import Definitions.hex_b2.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotNonemptyZero
import Definitions.hex_4d.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LawsT
import Definitions.hex_83.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFormsFiniteGL
import Definitions.hex_d2.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodToralTwistStable
import Definitions.hex_1a.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRecordCgTrueT
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting
open Formalism.BasicNotions Formalism.MainNotions.N Formalism.L2.Host GlobalTheory.CuspRep NumberField IsDedekindDomain GlobalTheory.LocGL GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem GlobalTheory.HeightCounting.CGTrueT.ralg {hT D T} (C : CGTrueT hT D T) a (π : D.naut.CG a) :
    haveI := host_isCMField D.host; D.naut.ralg π ↔ (C.e a π).IsRegAlg := by sorry
