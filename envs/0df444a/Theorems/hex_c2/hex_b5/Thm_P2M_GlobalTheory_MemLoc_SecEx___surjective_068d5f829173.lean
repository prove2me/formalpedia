-- Prove2me | Theorems.hex_c2.hex_b5.Thm_P2M_GlobalTheory_MemLoc_SecEx___surjective_068d5f829173
-- name    : P2M_GlobalTheory_MemLoc_SecEx___surjective_068d5f829173
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T06:33:07.704446+00:00
-- url     : https://prove2.me/theorems/c2b591ba-4e6d-5f1b-9284-3510e99bf4ce
-- title:
--   P2 M Global Theory Mem Loc Sec Ex   surjective 068d5f829173: P2 M Global Theory Mem Loc Sec Ex   surjective 068d5f829173
-- statement:
--   The P2 M Global Theory Mem Loc Sec Ex   surjective 068d5f829173 construction uses the P2 M Global Theory Mem Loc Sec Ex   surjective 068d5f829173 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsBdRPlusSectionOfTheta.lean#L56-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsBdRPlusSectionOfTheta.lean#L56-L66

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_7b.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsBdRPlusSectionOfTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.SecEx
variable (l : ℕ) [Fact l.Prime]

theorem P2M_GlobalTheory_MemLoc_SecEx___surjective_068d5f829173 : Function.Surjective (Per.θ l) := by sorry

alias «GlobalTheory».«MemLoc».«SecEx».«θ_surjective» := P2M_GlobalTheory_MemLoc_SecEx___surjective_068d5f829173
